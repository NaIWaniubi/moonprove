// The solver's contract: an answer of `Unsat` means no assignment satisfies the
// constraints, and every `Sat` answer comes with an assignment that does.
//
// The property test below is the reason this file exists: it enumerates the same
// space by brute force and compares. If the solver ever answered a query wrong,
// these tests would find it on the small terms they cover.

///|
fn is_unsat(sat : @core.Sat) -> Bool {
  match sat {
    @core.Sat::Unsat => true
    _ => false
  }
}

///|
fn is_sat(sat : @core.Sat) -> Bool {
  match sat {
    @core.Sat::Sat(_) => true
    _ => false
  }
}

///|
fn vars_for(ids : Array[Int32]) -> Array[@core.SymVar] {
  ids.map(fn(id) { @core.SymVar::{ id, name: "v\{id}", sort: @core.Sort::Int(4) } })
}

///|
fn brute_force_sat(
  vars : Array[@core.SymVar],
  constraints : Array[@core.Term],
  ranges : Map[Int32, (Int, Int)],
) -> Map[Int32, Int]? {
  let model : Map[Int32, Int] = Map([])
  brute_rec(vars, constraints, ranges, model, 0)
}

///|
fn brute_rec(
  vars : Array[@core.SymVar],
  constraints : Array[@core.Term],
  ranges : Map[Int32, (Int, Int)],
  model : Map[Int32, Int],
  index : Int,
) -> Map[Int32, Int]? {
  if index == vars.length() {
    let holds = constraints.all(fn(c) { eval_bool(c, model) })
    return if holds { Some(model.copy()) } else { None }
  }
  let id = vars[index].id
  let range = ranges.get(id).unwrap()
  let mut value = range.0
  while value <= range.1 {
    model.set(id, value)
    match brute_rec(vars, constraints, ranges, model, index + 1) {
      Some(found) => return Some(found)
      None => ()
    }
    value = value + 1
  }
  ignore(model.remove(id))
  None
}

///|
test "a trivially false constraint is unsatisfiable" {
  let vars = vars_for([1])
  let (sat, trace) = solve(vars, [@core.False])
  assert_true(is_unsat(sat))
  assert_true(trace.steps.length() > 0)
}

///|
fn division_rewrite_agrees(orig : @core.Term) -> Bool {
  let rewritten = clear_division(orig)
  let env : Map[Int32, Int] = Map([])
  let mut x = -12
  while x <= 12 {
    let mut b = -12
    while b <= 12 {
      env.set(1, x)
      env.set(2, b)
      if eval_bool(orig, env) != eval_bool(rewritten, env) {
        return false
      }
      b = b + 1
    }
    x = x + 1
  }
  true
}

///|
test "division comparison rewrites agree with truncating division" {
  // Every sign combination is checked exhaustively: the negative-dividend
  // branch is where floor semantics used to disagree with MoonBit.
  let x : @core.Term = Var(1)
  let b : @core.Term = Var(2)
  for k in [1, 2, 3, 5] {
    assert_true(division_rewrite_agrees(Lt(DivLit(x, k), b)))
    assert_true(division_rewrite_agrees(Le(DivLit(x, k), b)))
    assert_true(division_rewrite_agrees(Eq(DivLit(x, k), b)))
    assert_true(division_rewrite_agrees(Lt(b, DivLit(x, k))))
    assert_true(division_rewrite_agrees(Le(b, DivLit(x, k))))
    assert_true(division_rewrite_agrees(Eq(b, DivLit(x, k))))
    assert_true(division_rewrite_agrees(Not(Eq(DivLit(x, k), b))))
  }
}

///|
test "no constraints is satisfiable with the empty model" {
  let vars = vars_for([1])
  let (sat, _) = solve(vars, [])
  assert_true(is_sat(sat))
}

///|
test "a narrow range yields a model" {
  // 1 < v1 <= 3 leaves 2 and 3.
  let vars = vars_for([1])
  let (sat, _) = solve(vars, [@core.Lt(@core.Lit(1), @core.Var(1)), @core.Le(@core.Var(1), @core.Lit(3))])
  match sat {
    @core.Sat::Sat(model) =>
      match model.get(1) {
        Some(v) => assert_true(v > 1 && v <= 3)
        None => abort("no assignment for v1")
      }
    _ => abort("expected a model")
  }
}

///|
test "contradictory bounds are unsatisfiable" {
  let vars = vars_for([1])
  let (sat, _) = solve(vars, [@core.Lt(@core.Var(1), @core.Lit(0)), @core.Lt(@core.Lit(0), @core.Var(1))])
  assert_true(is_unsat(sat))
}

///|
test "an equality pins the variable" {
  let vars = vars_for([1])
  let (sat, trace) = solve(vars, [@core.Eq(@core.Var(1), @core.Lit(7))])
  match sat {
    @core.Sat::Sat(model) => assert_eq(model.get(1), Some(7))
    @core.Sat::Unsat => abort("unexpected Unsat for x == 7")
    @core.Sat::Unknown(reason) => abort("unexpected Unknown: " + reason)
  }
  // The trace must say how the answer was reached.
  assert_true(trace.steps.length() > 0)
}

///|
test "a logically implied constraint is not a model" {
  // v1 == 5 and v1 != 5 cannot both hold.
  let vars = vars_for([1])
  let (sat, _) = solve(vars, [
    @core.Eq(@core.Var(1), @core.Lit(5)),
    @core.Ne(@core.Var(1), @core.Lit(5)),
  ])
  assert_true(is_unsat(sat))
}

///|
test "the solver agrees with brute force on every small query" {
  let vars = vars_for([1, 2])
  let ranges : Map[Int32, (Int, Int)] = Map([])
  ranges.set(1, (0, 3))
  ranges.set(2, (0, 2))
  let queries : Array[Array[@core.Term]] = [
    [],
    [@core.Lt(@core.Var(1), @core.Var(2))],
    [@core.Le(@core.Var(2), @core.Var(1))],
    [@core.Eq(@core.Var(1), @core.Lit(0)), @core.Eq(@core.Var(2), @core.Lit(0))],
    [@core.Lt(@core.Var(1), @core.Lit(1)), @core.Lt(@core.Var(2), @core.Lit(1))],
    [@core.Ne(@core.Var(1), @core.Lit(2))],
    [@core.Eq(@core.Add(@core.Var(1), @core.Var(2)), @core.Lit(3))],
    [@core.Lt(@core.Add(@core.Var(1), @core.Var(2)), @core.Lit(1))],
    [@core.Eq(@core.Var(1), @core.Lit(1)), @core.Eq(@core.Var(2), @core.Lit(1))],
    [@core.Or(@core.Lt(@core.Var(1), @core.Lit(1)), @core.Lt(@core.Var(2), @core.Lit(1)))],
  ]
  for query in queries {
    let (sat, _) = solve(vars, query)
    let expected = brute_force_sat(vars, query, ranges)
    match (sat, expected) {
      (@core.Sat::Unsat, None) => ()
      (@core.Sat::Sat(model), Some(_)) => {
        // The solver's own model has to satisfy the constraints.
        let holds = query.all(fn(c) { eval_bool(c, model) })
        assert_true(holds)
      }
      (@core.Sat::Unknown(_), _) => abort("unexpected unknown on a tiny query")
      (_, _) => abort("solver and brute force disagree")
    }
  }
}

///|
test "a wide range that cannot be enumerated reports unknown" {
  // Three 30-bit variables linked by one equation: no single variable or pair
  // of boundary probes closes the equation, and the product is far beyond the
  // assignment budget, so the answer is Unknown rather than a silent wrong one.
  let vars : Array[@core.SymVar] = [
    @core.SymVar::{ id: 1, name: "a", sort: @core.Sort::Int(30) },
    @core.SymVar::{ id: 2, name: "b", sort: @core.Sort::Int(30) },
    @core.SymVar::{ id: 3, name: "c", sort: @core.Sort::Int(30) },
  ]
  let tiny : Budget = { nodes: 1000, assignments: 500 }
  let query : @core.Term = @core.Eq(
    @core.Add(@core.Add(@core.Var(1), @core.Var(2)), @core.Var(3)),
    @core.Lit(12345),
  )
  let (sat, _) = solve(vars, [query], budget=tiny)
  match sat {
    @core.Sat::Unknown(_) => ()
    @core.Sat::Unsat => abort("a satisfiable wide query was reported Unsat")
    @core.Sat::Sat(m) => assert_true(eval_bool(query, m))
  }
}

///|
test "an empty range is unsatisfiable" {
  let vars : Array[@core.SymVar] = [
    @core.SymVar::{ id: 1, name: "a", sort: @core.Sort::Int(4) },
  ]
  // A 4-bit signed range is [-8, 7], so v1 < -8 leaves nothing.
  let (sat, _) = solve(vars, [@core.Lt(@core.Var(1), @core.Lit(0 - 8))])
  assert_true(is_unsat(sat))
}

///|
/// A small deterministic generator for the differential test below.
fn qrand(state : Array[Int]) -> Int {
  state[0] = (state[0] * 75 + 74) % 65537
  state[0]
}

///|
fn gen_int_term(rng : Array[Int], depth : Int) -> @core.Term {
  let pick = qrand(rng) % 12
  if depth <= 0 || pick < 4 {
    match qrand(rng) % 3 {
      0 => @core.Term::Lit(qrand(rng) % 17 - 8)
      1 => @core.Term::Var(1)
      _ => @core.Term::Var(2)
    }
  } else {
    match pick % 7 {
      0 =>
        @core.Term::Add(
          gen_int_term(rng, depth - 1),
          gen_int_term(rng, depth - 1),
        )
      1 =>
        @core.Term::Sub(
          gen_int_term(rng, depth - 1),
          gen_int_term(rng, depth - 1),
        )
      2 =>
        @core.Term::MulLit(
          gen_int_term(rng, depth - 1),
          qrand(rng) % 5 - 2,
        )
      3 =>
        @core.Term::Wrap(
          @core.Term::Add(
            gen_int_term(rng, depth - 1),
            gen_int_term(rng, depth - 1),
          ),
          4,
        )
      4 =>
        @core.Term::DivLit(
          gen_int_term(rng, depth - 1),
          1 + qrand(rng) % 3,
        )
      5 =>
        @core.Term::ModLit(
          gen_int_term(rng, depth - 1),
          1 + qrand(rng) % 3,
        )
      _ => @core.Term::Neg(gen_int_term(rng, depth - 1))
    }
  }
}

///|
fn gen_bool_term(rng : Array[Int], depth : Int) -> @core.Term {
  if depth <= 0 || qrand(rng) % 3 == 0 {
    let a = gen_int_term(rng, depth)
    let b = gen_int_term(rng, depth)
    match qrand(rng) % 5 {
      0 => @core.Term::Lt(a, b)
      1 => @core.Term::Le(a, b)
      2 => @core.Term::Eq(a, b)
      3 => @core.Term::Ne(a, b)
      _ => @core.Term::Lt(b, a)
    }
  } else {
    match qrand(rng) % 6 {
      0 =>
        @core.Term::And(
          gen_bool_term(rng, depth - 1),
          gen_bool_term(rng, depth - 1),
        )
      1 =>
        @core.Term::Or(
          gen_bool_term(rng, depth - 1),
          gen_bool_term(rng, depth - 1),
        )
      2 => @core.Term::Not(gen_bool_term(rng, depth - 1))
      3 => @core.Term::True
      4 => @core.Term::False
      _ =>
        @core.Term::Eq(
          @core.Term::Ite(
            gen_bool_term(rng, depth - 1),
            gen_int_term(rng, depth - 1),
            gen_int_term(rng, depth - 1),
          ),
          @core.Term::Lit(0),
        )
    }
  }
}

///|
fn term_str(t : @core.Term) -> String {
  match t {
    @core.Term::Lit(n) => n.to_string()
    @core.Term::Var(id) => "v" + id.to_string()
    @core.Term::Add(a, b) => "(" + term_str(a) + "+" + term_str(b) + ")"
    @core.Term::Sub(a, b) => "(" + term_str(a) + "-" + term_str(b) + ")"
    @core.Term::MulLit(a, k) => "(" + term_str(a) + "*" + k.to_string() + ")"
    @core.Term::DivLit(a, k) => "(" + term_str(a) + "/" + k.to_string() + ")"
    @core.Term::ModLit(a, k) => "(" + term_str(a) + "%" + k.to_string() + ")"
    @core.Term::Neg(a) => "(-" + term_str(a) + ")"
    @core.Term::Wrap(a, w) => "w" + w.to_string() + "(" + term_str(a) + ")"
    @core.Term::Ite(c, a, b) =>
      "(ite " + term_str(c) + " " + term_str(a) + " " + term_str(b) + ")"
    @core.Term::Lt(a, b) => "(" + term_str(a) + "<" + term_str(b) + ")"
    @core.Term::Le(a, b) => "(" + term_str(a) + "<=" + term_str(b) + ")"
    @core.Term::Eq(a, b) => "(" + term_str(a) + "==" + term_str(b) + ")"
    @core.Term::Ne(a, b) => "(" + term_str(a) + "!=" + term_str(b) + ")"
    @core.Term::Not(a) => "!" + term_str(a)
    @core.Term::And(a, b) => "(" + term_str(a) + "&&" + term_str(b) + ")"
    @core.Term::Or(a, b) => "(" + term_str(a) + "||" + term_str(b) + ")"
    @core.Term::True => "true"
    @core.Term::False => "false"
    _ => "?"
  }
}

///|
fn model_str(model : Map[Int32, Int]) -> String {
  let parts : Array[String] = []
  model.each(fn(id, v) { parts.push("v" + id.to_string() + "=" + v.to_string()) })
  parts.sort()
  parts.join(", ")
}

///|
/// Brute force over the 4-bit domain [-8, 7] x [-8, 7].
fn brute_has_model(
  constraints : Array[@core.Term],
) -> Bool {
  let env : Map[Int32, Int] = Map([])
  let mut x = -8
  while x <= 7 {
    let mut y = -8
    while y <= 7 {
      env.set(1, x)
      env.set(2, y)
      if constraints.all(fn(c) { eval_bool(c, env) }) {
        return true
      }
      y = y + 1
    }
    x = x + 1
  }
  false
}

///|
test "the solver never disagrees with brute force on random 4-bit queries" {
  // Small signed width makes exhaustive enumeration cheap, and the generated
  // terms include wrapping, division, modulo, negations and disjunctions —
  // exactly the rewrites that historically produced wrong Unsat answers.
  let vars = vars_for([1, 2])
  let rng = [20261217]
  let mut sat_n = 0
  let mut unsat_n = 0
  let mut unknown_n = 0
  let mut qi = 0
  while qi < 160 {
    let count = 1 + qrand(rng) % 2
    let constraints : Array[@core.Term] = []
    let mut ci = 0
    while ci < count {
      constraints.push(gen_bool_term(rng, 2))
      ci = ci + 1
    }
    let has_model = brute_has_model(constraints)
    let (sat, _) = solve(vars, constraints)
    match sat {
      @core.Sat::Unsat => {
        unsat_n = unsat_n + 1
        assert_false(
          has_model,
          msg="solver returned Unsat but a model exists",
        )
      }
      @core.Sat::Sat(model) => {
        sat_n = sat_n + 1
        // A variable the query never constrained may be omitted from the model
        // ("every variable the solver had to decide"), so only check present
        // assignments.
        let mut in_range = true
        match model.get(1) {
          Some(x) => if x < -8 || x > 7 {
            in_range = false
          }
          None => ()
        }
        match model.get(2) {
          Some(y) => if y < -8 || y > 7 {
            in_range = false
          }
          None => ()
        }
        assert_true(in_range)
        // A variable the query never mentions may be omitted from the model;
        // fill it with an in-range value before evaluating the original terms.
        let full = model.copy()
        if full.get(1) == None {
          full.set(1, -8)
        }
        if full.get(2) == None {
          full.set(2, -8)
        }
        let holds = constraints.all(fn(c) { eval_bool(c, full) })
        if !holds {
          let detail =
            "FAILQ " + qi.to_string() + " (" +
            constraints.map(term_str).join(" ; ") + ") model=" +
            model_str(model)
          println(detail)
          abort(detail)
        }
      }
      @core.Sat::Unknown(_) => {
        unknown_n = unknown_n + 1
      }
    }
    qi = qi + 1
  }
  assert_true(sat_n > 0, msg="generator produced no satisfiable queries")
  assert_true(unsat_n > 0, msg="generator produced no unsatisfiable queries")
  assert_true(unknown_n == 0, msg="solver gave up on a finite 4-bit query")
}
