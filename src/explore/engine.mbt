// Symbolic execution: the path-sensitive engine.
//
// The engine walks a function body once, but carries *all* live paths at once:
// a state is a (path condition, symbolic store) pair, and a branch forks it. That
// is what makes the answer path-sensitive without re-walking the program.
//
// Loops are the interesting part. A loop cannot be unrolled symbolically forever,
// so `while` is handled by *induction*: the invariant must hold on entry, be
// preserved by one arbitrary iteration, and imply the exit condition's negation
// (plus the invariant) at every exit. That is a finite obligation set for an
// infinite loop, which is why the tool can verify loops at all.

///|
/// The symbolic value a variable holds on a path.
///
/// Kept as a term rather than a concrete value: the whole point is to reason
/// about *all* values at once.
pub(all) struct SymVal {
  term : @core.Term
  sort : @core.Sort
  /// `Some(reason)` when the value was produced by an expression outside the
  /// supported logic. Such a value may not be used to claim anything; every
  /// obligation that depends on it becomes `unknown`.
  unknown : String?
} derive(Debug, Eq)

///|
/// One execution path through a function.
pub(all) struct PathState {
  /// Constraints that hold on this path.
  assumes : Array[@core.Term]
  /// Variables bound on this path.
  store : Map[String, SymVal]
  /// How many `while` loops this path has entered; used for loop obligations.
  mut loops : Int
  /// `Some(reason)` when the path lost information (an unsupported branch
  /// condition, an earlier undecided assertion, an unproved loop invariant).
  /// A satisfiable counterexample query on a tainted path is reported as
  /// `unknown`, never as `violated`, because the model may not be reachable.
  mut taint : String?
} derive(Debug)

///|
/// The engine's result for one function.
pub(all) struct FnResult {
  name : String
  /// Every obligation the function produced, with the path count that produced
  /// it, so the caller can price the proof.
  goals : Array[GoalDraft]
  /// Paths abandoned because the explorer hit a bound.
  truncated : Int
} derive(Debug)

///|
/// A goal plus the variable table it was built against.
pub(all) struct GoalDraft {
  goal : @core.Goal
  vars : Array[@core.SymVar]
  outcome : @core.GoalOutcome
  paths : Int
} derive(Debug)

///|
/// The symbolic state machine for one function.
priv struct Engine {
  /// Analytical integer width of the program under verification.
  width : Int
  /// Fresh variable supply, shared across the function's paths so ids are unique
  /// within the report.
  next_var : Array[@core.SymVar]
  next_id : Array[Int32]
  /// Total paths explored across all obligations.
  paths : Array[Int]
  truncated : Array[Int]
  /// Goals produced by statements (assertions and loop obligations), in body
  /// order. Contract goals are added by `verify_fn` around them.
  last_goals : Array[GoalDraft]
  /// `len(x)` terms, so the same length is one variable everywhere.
  len_cache : Map[String, Int32]
  /// Paths that reached a `return`, which is where a postcondition is checked.
  exits : Array[PathState]
}

///|
/// Verifies one function: its contract first, then every `assert` in its body.
///
/// The order matters for the report — contract obligations are what a reader
/// looks at first — and it is also what lets an `assert` be reported with the
/// contract's assumptions already in scope.
pub fn verify_fn(fn_ : @symir.Fn, width : Int) -> FnResult {
  let vars : Array[@core.SymVar] = []
  let engine : Engine = {
    width,
    next_var: vars,
    next_id: [1],
    paths: [0],
    truncated: [0],
    last_goals: [],
    len_cache: Map([]),
    exits: [],
  }
  let goals : Array[GoalDraft] = []
  // Entry store: every parameter its own fresh symbolic variable.
  let entry : Map[String, SymVal] = Map([])
  for param in fn_.params {
    let id = fresh(engine, param.name, if param.nat {
      @core.Sort::Nat
    } else {
      @core.Sort::Int(width)
    })
    let sort = if param.nat { @core.Sort::Nat } else { @core.Sort::Int(width) }
    entry.set(param.name, {
      term: @core.Term::Var(id),
      sort,
      unknown: None,
    })
  }
  // The `nat` assumption is part of the specification of the parameter, not a
  // hint: without it a length could be negative and every bound proof would be
  // vacuous.
  // Every parameter is assumed inside the range the solver reasons about. This is
  // not a claim about the language: it is the domain of the analysis, and stating it
  // makes a proof ("holds for all inputs in the box") and a counterexample ("this
  // value in the box") talk about the same set.
  let env_assumes : Array[@core.Term] = []
  for param in fn_.params {
    match entry.get(param.name) {
      Some(value) =>
        match value.sort {
          @core.Sort::Nat =>
            env_assumes.push(@core.Term::Le(@core.Term::Lit(0), value.term))
          @core.Sort::Int(bits) => {
            let half = @solver.half_range(bits)
            env_assumes.push(@core.Term::Le(@core.Term::Lit(0 - half), value.term))
            env_assumes.push(
              @core.Term::Le(value.term, @core.Term::Lit(half - 1)),
            )
          }
          @core.Sort::Bool => ()
        }
      None => ()
    }
  }
  // Preconditions must hold on entry. Each becomes a goal over all inputs, and
  // every supported precondition is also assumed by the body (a contract is an
  // assumption for the callee as well as an obligation for the caller). An
  // unsupported precondition is reported as `unknown`, never dropped.
  let req_terms : Array[@core.Term] = []
  for req in fn_.requires {
    match eval_expr(engine, req, entry) {
      Unsupported(reason) => {
        goals.push({
          goal: @core.Goal::{
            label: "require",
            span: span_at(expr_line(req)),
            assumptions: env_assumes.copy(),
            conclusion: @core.Term::True,
          },
          vars: engine.next_var.copy(),
          outcome: @core.GoalOutcome::Unknown(
            "unsupported require expression: " + reason,
          ),
          paths: 1,
        })
      }
      Value(cond) => {
        req_terms.push(cond)
        let violation = env_assumes.copy()
        violation.push(@core.Term::Not(cond))
        let (sat, trace) = @solver.solve(engine.next_var.copy(), violation)
        goals.push({
          goal: @core.Goal::{
            label: "require",
            span: span_at(expr_line(req)),
            assumptions: env_assumes.copy(),
            conclusion: cond,
          },
          vars: engine.next_var.copy(),
          outcome: outcome_of(sat, trace, None),
          paths: 1,
        })
      }
    }
  }
  // Walk the body from the entry state, collecting assertions and the return
  // value per path.
  let start_assumes = env_assumes.copy()
  for t in req_terms {
    start_assumes.push(t)
  }
  let start : PathState = {
    assumes: start_assumes,
    store: entry,
    loops: 0,
    taint: None,
  }
  let ends = exec_block(engine, fn_.body, [start], width)
  // A function with no explicit `return` exits at the end of its body, so those
  // paths count as exits too.
  let exit_states = engine.exits.copy()
  for state in ends {
    exit_states.push(state)
  }
  // Postconditions must hold at every exit.
  for ens in fn_.ensures {
    for end_state in exit_states {
      match eval_expr(engine, ens, end_state.store) {
        Unsupported(reason) => {
          goals.push({
            goal: @core.Goal::{
              label: "ensure",
              span: span_at(expr_line(ens)),
              assumptions: end_state.assumes.copy(),
              conclusion: @core.Term::True,
            },
            vars: engine.next_var.copy(),
            outcome: @core.GoalOutcome::Unknown(
              "unsupported ensure expression: " + reason,
            ),
            paths: 1,
          })
        }
        Value(cond) => {
          let violation = end_state.assumes.copy()
          violation.push(@core.Term::Not(cond))
          let (sat, trace) = @solver.solve(engine.next_var.copy(), violation)
          goals.push({
            goal: @core.Goal::{
              label: "ensure",
              span: span_at(expr_line(ens)),
              assumptions: end_state.assumes.copy(),
              conclusion: cond,
            },
            vars: engine.next_var.copy(),
            outcome: outcome_of(sat, trace, end_state.taint),
            paths: 1,
          })
        }
      }
    }
  }
  // Body goals come after the contract goals, in the order they were met.
  for draft in engine.last_goals {
    goals.push(draft)
  }
  {
    name: fn_.name,
    goals,
    truncated: engine.truncated[0],
  }
}

///|
/// Execute a statement list over a set of incoming paths, returning the paths
/// that reach the end.
fn exec_block(
  engine : Engine,
  stmts : Array[@symir.Stmt],
  incoming : Array[PathState],
  width : Int,
) -> Array[PathState] {
  let mut states = incoming
  for stmt in stmts {
    states = exec_stmt(engine, stmt, states, width)
    if states.length() == 0 {
      // Every path diverged (returned): nothing after this statement can run.
      return states
    }
  }
  states
}

///|
fn exec_stmt(
  engine : Engine,
  stmt : @symir.Stmt,
  incoming : Array[PathState],
  width : Int,
) -> Array[PathState] {
  match stmt {
    @symir.Stmt::Let(let_) => {
      let out : Array[PathState] = []
      for state in incoming {
        let next = copy_state(state)
        let sort = infer_sort(let_.value, state.store, width)
        match eval_expr(engine, let_.value, state.store) {
          Value(term) => {
            next.store.set(let_.name, { term, sort, unknown: None })
            out.push(next)
          }
          Unsupported(reason) => {
            // Keep the path alive with a tainted binding: any later obligation
            // that reads this variable becomes `unknown`, never silently absent.
            let id = fresh(engine, let_.name, sort)
            next.store.set(let_.name, {
              term: @core.Term::Var(id),
              sort,
              unknown: Some(reason),
            })
            out.push(next)
          }
        }
      }
      out
    }
    @symir.Stmt::Assign(assign) => {
      let out : Array[PathState] = []
      for state in incoming {
        let next = copy_state(state)
        let sort = match state.store.get(assign.name) {
          Some(value) => value.sort
          None => infer_sort(assign.value, state.store, width)
        }
        match eval_expr(engine, assign.value, state.store) {
          Value(term) => {
            next.store.set(assign.name, { term, sort, unknown: None })
            out.push(next)
          }
          Unsupported(reason) => {
            let id = fresh(engine, assign.name, sort)
            next.store.set(assign.name, {
              term: @core.Term::Var(id),
              sort,
              unknown: Some(reason),
            })
            out.push(next)
          }
        }
      }
      out
    }
    @symir.Stmt::If(if_) => {
      let out : Array[PathState] = []
      for state in incoming {
        engine.paths[0] = engine.paths[0] + 1
        match eval_expr(engine, if_.cond, state.store) {
          Value(cond) => {
            let then_state = copy_state(state)
            then_state.assumes.push(cond)
            let else_state = copy_state(state)
            else_state.assumes.push(@core.Term::Not(cond))
            let then_out = exec_block(engine, if_.then_, [then_state], width)
            let else_out = exec_block(engine, if_.else_, [else_state], width)
            for s in then_out {
              out.push(s)
            }
            for s in else_out {
              out.push(s)
            }
          }
          Unsupported(reason) => {
            // We cannot evaluate the branch condition, so both branches are
            // explored without assuming either outcome and the states are
            // marked tainted. Obligations inside are still visited (never
            // silently skipped); proofs that do not rely on the condition stay
            // valid, counterexamples become `unknown`.
            let note = "if condition is outside the supported logic: " + reason
            let then_state = copy_state(state)
            add_taint(then_state, note)
            let else_state = copy_state(state)
            add_taint(else_state, note)
            let then_out = exec_block(engine, if_.then_, [then_state], width)
            let else_out = exec_block(engine, if_.else_, [else_state], width)
            for s in then_out {
              out.push(s)
            }
            for s in else_out {
              out.push(s)
            }
          }
        }
      }
      out
    }
    @symir.Stmt::While(while_) => exec_while(engine, while_, incoming, width)
    @symir.Stmt::Ret(ret) => {
      // A return ends the path: the exit states are recorded for the postcondition
      // and the path must NOT continue into the statements after the `if` that
      // contained it. `exec_block` therefore treats an empty result as "every path
      // ended".
      for state in incoming {
        match eval_expr(engine, ret.value, state.store) {
          Value(term) => {
            // A return ends the path: freeze its exit value in a synthetic
            // variable so a postcondition can name it.
            let next = copy_state(state)
            let id = fresh(engine, "return", @core.Sort::Int(width))
            next.store.set("return_val", {
              term: @core.Term::Var(id),
              sort: @core.Sort::Int(width),
              unknown: None,
            })
            next.assumes.push(@core.Term::Eq(@core.Term::Var(id), term))
            engine.exits.push(next)
          }
          Unsupported(reason) => {
            let next = copy_state(state)
            let id = fresh(engine, "return", @core.Sort::Int(width))
            let note = "return value is outside the supported logic: " + reason
            next.store.set("return_val", {
              term: @core.Term::Var(id),
              sort: @core.Sort::Int(width),
              unknown: Some(reason),
            })
            add_taint(next, note)
            engine.exits.push(next)
          }
        }
      }
      // The exits were recorded above; nothing continues past a `return`.
      []
    }
    @symir.Stmt::Assert(assert_) => {
      let out : Array[PathState] = []
      for state in incoming {
        engine.paths[0] = engine.paths[0] + 1
        match eval_expr(engine, assert_.cond, state.store) {
          Unsupported(reason) => {
            // An assertion outside the supported logic is an undecided
            // obligation, not a skipped one. Do not assume it holds, and mark
            // later obligations on this path tainted.
            engine.last_goals.push({
              goal: @core.Goal::{
                label: "assert",
                span: span_at(assert_.line),
                assumptions: state.assumes.copy(),
                conclusion: @core.Term::True,
              },
              vars: engine.next_var.copy(),
              outcome: @core.GoalOutcome::Unknown(
                "unsupported assertion: " + reason,
              ),
              paths: engine.paths[0],
            })
            let next = copy_state(state)
            add_taint(
              next,
              "an earlier assertion is outside the supported logic: " + reason,
            )
            out.push(next)
          }
          Value(cond) => {
            // Build the violation query: the path holds and the assertion does
            // not. `Unsat` for it is the proof.
            let violation : Array[@core.Term] = []
            for a in state.assumes {
              violation.push(a)
            }
            violation.push(@core.Term::Not(cond))
            let (sat, trace) = @solver.solve(engine.next_var.copy(), violation)
            let outcome = outcome_of(sat, trace, state.taint)
            engine.last_goals.push({
              goal: @core.Goal::{
                label: "assert",
                span: span_at(assert_.line),
                assumptions: state.assumes.copy(),
                conclusion: cond,
              },
              vars: engine.next_var.copy(),
              outcome,
              paths: engine.paths[0],
            })
            // Execution continues only on the path where the assertion held.
            let next = copy_state(state)
            next.assumes.push(cond)
            out.push(next)
          }
        }
      }
      out
    }
    @symir.Stmt::Call(call) => exec_call(engine, call, incoming, width)
  }
}

///|
/// A loop, verified by induction rather than unrolled.
///
/// The obligations are the three a reader of Hoare logic expects:
///
///   1. the invariant holds when the loop is entered;
///   2. for an *arbitrary* state satisfying the invariant and the condition
///      (loop-modified variables are replaced by fresh symbols first),
///      executing the body re-establishes the invariant;
///   3. after the loop, the invariant and the negated condition hold for fresh
///      symbols standing for whatever the loop left behind.
///
/// Step 2 is why the body entry state is havoced before the invariant is
/// assumed: checking preservation only from the loop's initial values would be
/// a one-step unrolling, not induction. Step 3 is why the exit state is havoced
/// and re-assumes the invariant: keeping the pre-loop values is how an assertion
/// like `i == 0` after `while i < n { i = i + 1 }` used to be "proved".
///
/// A loop with no invariant cannot be verified; it is reported as `bounded`,
/// its modified variables are havoced and tainted, and every later obligation
/// that depends on them becomes `unknown` rather than being proved from stale
/// pre-loop values.
fn exec_while(
  engine : Engine,
  while_ : @symir.WhileStmt,
  incoming : Array[PathState],
  width : Int,
) -> Array[PathState] {
  let out : Array[PathState] = []
  let assigned : Array[String] = []
  collect_assigned(while_.body, assigned)
  for state in incoming {
    engine.paths[0] = engine.paths[0] + 1
    if while_.invariants.length() == 0 {
      engine.last_goals.push({
        goal: @core.Goal::{
          label: "loop invariant",
          span: span_at(while_.line),
          assumptions: state.assumes.copy(),
          conclusion: @core.Term::False,
        },
        vars: engine.next_var.copy(),
        outcome: @core.GoalOutcome::Bounded(
          "loop has no invariant: an unbounded loop cannot be verified; add `invariant`",
        ),
        paths: engine.paths[0],
      })
      let next = havoc_state(engine, state, assigned)
      add_taint(
        next,
        "loop has no invariant: the effect of the loop on modified variables is unknown",
      )
      // On normal exit the condition is false for the havoced state. Assuming
      // its negation is sound for every terminating execution, and the taint
      // keeps downstream counterexamples honest.
      match eval_expr(engine, while_.cond, next.store) {
        Value(c) => next.assumes.push(@core.Term::Not(c))
        Unsupported(reason) =>
          add_taint(
            next,
            "loop condition is outside the supported logic: " + reason,
          )
      }
      out.push(next)
      continue
    }
    // Evaluate the invariants and the condition in the entry state first.
    let (entry_inv, entry_inv_err) = eval_invariants(
      engine,
      while_.invariants,
      state.store,
    )
    match (entry_inv_err, eval_expr(engine, while_.cond, state.store)) {
      (None, Value(_)) => {
        // (1) The invariant holds on entry.
        let entry_violation : Array[@core.Term] = []
        for a in state.assumes {
          entry_violation.push(a)
        }
        entry_violation.push(@core.Term::Not(conjunct(entry_inv)))
        let (entry_sat, entry_trace) = @solver.solve(
          engine.next_var.copy(),
          entry_violation,
        )
        let entry_outcome = outcome_of(entry_sat, entry_trace, state.taint)
        let mut invariant_proved = match entry_outcome {
          @core.GoalOutcome::Holds => true
          _ => false
        }
        engine.last_goals.push({
          goal: @core.Goal::{
            label: "invariant on entry",
            span: span_at(while_.line),
            assumptions: state.assumes.copy(),
            conclusion: conjunct(entry_inv),
          },
          vars: engine.next_var.copy(),
          outcome: entry_outcome,
          paths: engine.paths[0],
        })
        // (2) Preservation: start from an arbitrary state satisfying the
        // invariant and the condition. Replace every variable the body can
        // modify with a fresh symbol, then re-evaluate the invariant and the
        // condition in that havoced store.
        let body_entry = havoc_state(engine, state, assigned)
        let (arb_inv, arb_inv_err) = eval_invariants(
          engine,
          while_.invariants,
          body_entry.store,
        )
        match (arb_inv_err, eval_expr(engine, while_.cond, body_entry.store)) {
          (None, Value(arb_cond)) => {
            for t in arb_inv {
              body_entry.assumes.push(t)
            }
            body_entry.assumes.push(arb_cond)
            body_entry.loops = body_entry.loops + 1
            let body_exits = exec_block(engine, while_.body, [body_entry], width)
            for exit_state in body_exits {
              // The invariant must be re-evaluated in the state *after* the
              // body: the pre-body term mentions the old symbols and was
              // already assumed, which proved preservation vacuously.
              let (post_inv, post_inv_err) = eval_invariants(
                engine,
                while_.invariants,
                exit_state.store,
              )
              match post_inv_err {
                None => {
                  let pviol : Array[@core.Term] = []
                  for a in exit_state.assumes {
                    pviol.push(a)
                  }
                  pviol.push(@core.Term::Not(conjunct(post_inv)))
                  let (psat, ptrace) = @solver.solve(
                    engine.next_var.copy(),
                    pviol,
                  )
                  let poutcome = outcome_of(psat, ptrace, exit_state.taint)
                  match poutcome {
                    @core.GoalOutcome::Holds => ()
                    _ => invariant_proved = false
                  }
                  engine.last_goals.push({
                    goal: @core.Goal::{
                      label: "invariant preserved",
                      span: span_at(while_.line),
                      assumptions: exit_state.assumes.copy(),
                      conclusion: conjunct(post_inv),
                    },
                    vars: engine.next_var.copy(),
                    outcome: poutcome,
                    paths: engine.paths[0],
                  })
                }
                Some(reason) => {
                  invariant_proved = false
                  engine.last_goals.push({
                    goal: @core.Goal::{
                      label: "invariant preserved",
                      span: span_at(while_.line),
                      assumptions: exit_state.assumes.copy(),
                      conclusion: @core.Term::True,
                    },
                    vars: engine.next_var.copy(),
                    outcome: @core.GoalOutcome::Unknown(
                      "unsupported loop invariant expression: " + reason,
                    ),
                    paths: engine.paths[0],
                  })
                }
              }
            }
            // (3) After the loop: havoc the modified variables and assume the
            // invariant and the negated condition in the fresh state, but only
            // when both induction obligations were actually proved.
            let after = havoc_state(engine, state, assigned)
            let (after_inv, after_inv_err) = eval_invariants(
              engine,
              while_.invariants,
              after.store,
            )
            match after_inv_err {
              None =>
                if invariant_proved {
                  for t in after_inv {
                    after.assumes.push(t)
                  }
                } else {
                  add_taint(
                    after,
                    "loop invariant was not proved; the post-loop state is over-approximated",
                  )
                }
              Some(reason) =>
                add_taint(
                  after,
                  "loop invariant is outside the supported logic: " + reason,
                )
            }
            match eval_expr(engine, while_.cond, after.store) {
              Value(c) => after.assumes.push(@core.Term::Not(c))
              Unsupported(reason) =>
                add_taint(
                  after,
                  "loop condition is outside the supported logic: " + reason,
                )
            }
            out.push(after)
          }
          (inv_err, cond_res) => {
            let reason = match inv_err {
              Some(r) => "unsupported loop invariant expression: " + r
              None =>
                match cond_res {
                  Unsupported(r) => "unsupported loop condition: " + r
                  Value(_) => "unsupported loop"
                }
            }
            invariant_proved = false
            engine.last_goals.push({
              goal: @core.Goal::{
                label: "invariant preserved",
                span: span_at(while_.line),
                assumptions: body_entry.assumes.copy(),
                conclusion: @core.Term::True,
              },
              vars: engine.next_var.copy(),
              outcome: @core.GoalOutcome::Unknown(reason),
              paths: engine.paths[0],
            })
            let after = havoc_state(engine, state, assigned)
            add_taint(after, reason)
            match eval_expr(engine, while_.cond, after.store) {
              Value(c) => after.assumes.push(@core.Term::Not(c))
              Unsupported(_) => ()
            }
            out.push(after)
          }
        }
      }
      (inv_err, cond_res) => {
        let reason = match inv_err {
          Some(r) => "unsupported loop invariant expression: " + r
          None =>
            match cond_res {
              Unsupported(r) => "unsupported loop condition: " + r
              Value(_) => "unsupported loop"
            }
        }
        engine.last_goals.push({
          goal: @core.Goal::{
            label: "loop invariant",
            span: span_at(while_.line),
            assumptions: state.assumes.copy(),
            conclusion: @core.Term::True,
          },
          vars: engine.next_var.copy(),
          outcome: @core.GoalOutcome::Unknown(reason),
          paths: engine.paths[0],
        })
        let after = havoc_state(engine, state, assigned)
        add_taint(after, reason)
        match eval_expr(engine, while_.cond, after.store) {
          Value(c) => after.assumes.push(@core.Term::Not(c))
          Unsupported(_) => ()
        }
        out.push(after)
      }
    }
  }
  out
}

///|
/// Execute a call statement.
///
/// The surface language has no globals and passes arguments by value, so a call
/// statement cannot change any local variable of the caller. Every function in
/// the file is verified on its own, which is where its assertions are checked.
fn exec_call(
  _engine : Engine,
  call : @symir.CallStmt,
  incoming : Array[PathState],
  _width : Int,
) -> Array[PathState] {
  let _ = call.name
  let out : Array[PathState] = []
  for state in incoming {
    out.push(copy_state(state))
  }
  out
}

///|
fn eval_invariants(
  engine : Engine,
  invariants : Array[@symir.Expr],
  store : Map[String, SymVal],
) -> (Array[@core.Term], String?) {
  let terms : Array[@core.Term] = []
  for inv in invariants {
    match eval_expr(engine, inv, store) {
      Value(t) => terms.push(t)
      Unsupported(reason) => return (terms, Some(reason))
    }
  }
  (terms, None)
}

///|
fn outcome_of(
  sat : @core.Sat,
  trace : @solver.Trace,
  taint : String?,
) -> @core.GoalOutcome {
  match sat {
    // A proof under weaker assumptions is still a proof: missing path
    // information can only make the check stricter.
    @core.Sat::Unsat => @core.GoalOutcome::Holds
    @core.Sat::Sat(model) =>
      match taint {
        None => @core.GoalOutcome::Violated(model, trace.steps)
        Some(reason) =>
          @core.GoalOutcome::Unknown(
            "counterexample could not be confirmed because the path is tainted: " +
            reason,
          )
      }
    @core.Sat::Unknown(reason) => @core.GoalOutcome::Unknown(reason)
  }
}

///|
fn conjunct(terms : Array[@core.Term]) -> @core.Term {
  let mut acc = @core.Term::True
  for t in terms {
    acc = @core.Term::And(acc, t)
  }
  acc
}

///|
fn fresh(engine : Engine, name : String, sort : @core.Sort) -> Int32 {
  let id = engine.next_id[0]
  engine.next_id[0] = id + 1
  engine.next_var.push({ id, name, sort })
  id
}

///|
fn copy_state(state : PathState) -> PathState {
  {
    assumes: state.assumes.copy(),
    store: state.store.copy(),
    loops: state.loops,
    taint: state.taint,
  }
}

///|
fn add_taint(state : PathState, reason : String) -> Unit {
  match state.taint {
    None => state.taint = Some(reason)
    Some(existing) =>
      if !existing.contains(reason) {
        state.taint = Some(existing + "; " + reason)
      }
  }
}

///|
/// Collect every variable assigned anywhere in a statement list, including
/// nested branches and loops. These are the variables a `while` loop can modify
/// and therefore the ones it must havoc.
fn collect_assigned(stmts : Array[@symir.Stmt], out : Array[String]) -> Unit {
  for stmt in stmts {
    match stmt {
      @symir.Stmt::Assign(assign) =>
        if !contains_str(out, assign.name) {
          out.push(assign.name)
        }
      @symir.Stmt::If(if_) => {
        collect_assigned(if_.then_, out)
        collect_assigned(if_.else_, out)
      }
      @symir.Stmt::While(while_) => collect_assigned(while_.body, out)
      _ => ()
    }
  }
}

///|
fn contains_str(items : Array[String], needle : String) -> Bool {
  for item in items {
    if item == needle {
      return true
    }
  }
  false
}

///|
/// Replace every listed variable's binding with a fresh unconstrained symbol of
/// the same sort. This is the standard havoc step: the loop may leave any value
/// consistent with whatever is assumed afterwards.
fn havoc_state(
  engine : Engine,
  state : PathState,
  names : Array[String],
) -> PathState {
  let next = copy_state(state)
  for name in names {
    match state.store.get(name) {
      Some(value) => {
        let id = fresh(engine, name, value.sort)
        next.store.set(name, {
          term: @core.Term::Var(id),
          sort: value.sort,
          unknown: None,
        })
      }
      None => ()
    }
  }
  next
}

///|
fn span_at(line : Int32) -> @core.Span {
  {
    start: { line, col: 1 },
    end: { line, col: 2 },
  }
}

///|
fn expr_line(expr : @symir.Expr) -> Int32 {
  match expr {
    @symir.Expr::IntLit(e) => e.line
    @symir.Expr::VarRef(e) => e.line
    @symir.Expr::Bin(e) => e.line
    @symir.Expr::Un(e) => e.line
    @symir.Expr::Ite(e) => e.line
    @symir.Expr::App(e) => e.line
    @symir.Expr::Len(e) => e.line
  }
}

///|
fn infer_sort(expr : @symir.Expr, store : Map[String, SymVal], width : Int) -> @core.Sort {
  match expr {
    @symir.Expr::Len(_) => @core.Sort::Nat
    @symir.Expr::VarRef(v) =>
      match store.get(v.name) {
        Some(value) => value.sort
        None => @core.Sort::Int(width)
      }
    _ => @core.Sort::Int(width)
  }
}
