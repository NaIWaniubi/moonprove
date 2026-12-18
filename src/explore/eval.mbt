// Surface expression → logical term.
//
// This is where the verifier's honesty lives. Every construct either maps to a
// term with the *same* meaning at the program's bit width, or the translation
// fails with a reason and the statement is reported as `unknown`. There is no
// third option: a "close enough" term is how a verifier ends up proving
// something false.

///|
/// The result of translating a surface expression.
///
/// `Unsupported` carries the reason so the report can say *why* an obligation
/// was not decided instead of silently dropping it.
pub(all) enum EvalResult {
  /// A logical term with the same meaning at the program's width.
  Value(@core.Term)
  /// Outside the supported logic, with a human-readable reason.
  Unsupported(String)
}

///|
/// Translate an expression under a symbolic store.
fn eval_expr(
  engine : Engine,
  expr : @symir.Expr,
  store : Map[String, SymVal],
) -> EvalResult {
  match expr {
    @symir.Expr::IntLit(lit) => Value(@core.Term::Lit(lit.value))
    @symir.Expr::VarRef(v) =>
      match store.get(v.name) {
        None => Unsupported("unknown variable `" + v.name + "`")
        Some(value) =>
          match value.unknown {
            None => Value(value.term)
            Some(reason) =>
              Unsupported(
                "variable `" + v.name +
                "` depends on an expression outside the supported logic: " + reason,
              )
          }
      }
    @symir.Expr::Len(len_) =>
      // A length is its own fresh symbolic variable, non-negative by the `Nat`
      // assumption the function's parameter list carries. Two `len(a)` in one
      // function must name the same length, so the variable is cached by name.
      Value(len_term(engine, len_.name))
    @symir.Expr::Bin(bin) =>
      match eval_expr(engine, bin.lhs, store) {
        Unsupported(reason) => Unsupported(reason)
        Value(l) =>
          match eval_expr(engine, bin.rhs, store) {
            Unsupported(reason) => Unsupported(reason)
            Value(r) => bin_term(bin.op, l, r, engine.width)
          }
      }
    @symir.Expr::Un(un) =>
      match eval_expr(engine, un.operand, store) {
        Unsupported(reason) => Unsupported(reason)
        Value(t) =>
          match un.op {
            // Unary minus wraps at the program's width, exactly like `+`/`-`.
            @symir.UnOp::Neg => Value(@core.Term::Wrap(@core.Term::Neg(t), engine.width))
            @symir.UnOp::Not => Value(@core.Term::Not(truthy(t)))
          }
      }
    @symir.Expr::Ite(ite) =>
      match eval_expr(engine, ite.cond, store) {
        Unsupported(reason) => Unsupported(reason)
        Value(c) =>
          match eval_expr(engine, ite.then_, store) {
            Unsupported(reason) => Unsupported(reason)
            Value(a) =>
              match eval_expr(engine, ite.else_, store) {
                Unsupported(reason) => Unsupported(reason)
                Value(b) => Value(@core.Term::Ite(c, a, b))
              }
          }
      }
    @symir.Expr::App(app) =>
      Unsupported(
        "call `" + app.name +
        "(...)` in an expression is outside the supported logic",
      )
  }
}

///|
/// A binary operator as a term, or the reason it is outside the logic.
///
/// Addition, subtraction, multiplication, and unary negation wrap at the
/// program's fixed width, and forgetting that is the classic way to "prove" a
/// bound that overflows. Comparison yields 0/1, which matches MoonBit's `Bool`
/// being a distinct type only at the surface: the solver speaks integers, so the
/// translation is `ite(c, 1, 0)` where a boolean is needed.
fn bin_term(
  op : @symir.BinOp,
  l : @core.Term,
  r : @core.Term,
  width : Int,
) -> EvalResult {
  match op {
    @symir.BinOp::Add => Value(@core.Term::Wrap(@core.Term::Add(l, r), width))
    @symir.BinOp::Sub => Value(@core.Term::Wrap(@core.Term::Sub(l, r), width))
    @symir.BinOp::Mul =>
      match r {
        @core.Term::Lit(k) =>
          Value(@core.Term::Wrap(@core.Term::MulLit(l, k), width))
        _ =>
          match l {
            @core.Term::Lit(k) =>
              Value(@core.Term::Wrap(@core.Term::MulLit(r, k), width))
            // A product of two symbolic values is outside the logic on purpose:
            // the solver would have to be non-linear, and a bound proved by a
            // non-linear solver that is not complete is not a proof.
            _ =>
              Unsupported(
                "non-linear multiplication of two symbolic values is outside the supported logic",
              )
          }
      }
    @symir.BinOp::Div =>
      match r {
        @core.Term::Lit(k) =>
          if k == 0 {
            Unsupported("division by zero")
          } else {
            Value(@core.Term::DivLit(l, k))
          }
        _ =>
          Unsupported(
            "division by a symbolic value is outside the supported logic (use a non-zero literal divisor)",
          )
      }
    @symir.BinOp::Mod =>
      match r {
        @core.Term::Lit(k) =>
          if k == 0 {
            Unsupported("remainder by zero")
          } else {
            Value(@core.Term::ModLit(l, k))
          }
        _ =>
          Unsupported(
            "remainder by a symbolic value is outside the supported logic (use a non-zero literal divisor)",
          )
      }
    @symir.BinOp::Lt => Value(@core.Term::Lt(l, r))
    @symir.BinOp::Le => Value(@core.Term::Le(l, r))
    @symir.BinOp::Gt => Value(@core.Term::Lt(r, l))
    @symir.BinOp::Ge => Value(@core.Term::Le(r, l))
    @symir.BinOp::Eq => Value(@core.Term::Eq(l, r))
    @symir.BinOp::Ne => Value(@core.Term::Ne(l, r))
    @symir.BinOp::And => Value(@core.Term::And(truthy(l), truthy(r)))
    @symir.BinOp::Or => Value(@core.Term::Or(truthy(l), truthy(r)))
  }
}

///|
/// Treat an integer term as a boolean: non-zero is true.
///
/// The surface language has no separate boolean sort (a comparison *is* an
/// integer 0/1 in the term language), so this is the identity for comparisons
/// and a `!= 0` test otherwise.
fn truthy(t : @core.Term) -> @core.Term {
  match t {
    @core.Term::Lt(_, _) | @core.Term::Le(_, _) | @core.Term::Eq(_, _) |
    @core.Term::Ne(_, _) | @core.Term::And(_, _) | @core.Term::Or(_, _) |
    @core.Term::Not(_) | @core.Term::True | @core.Term::False => t
    _ => @core.Term::Ne(t, @core.Term::Lit(0))
  }
}

///|
/// A length used as a symbolic value.
///
/// Cached per name so `len(a)` in a precondition and `len(a)` in the body are the
/// same variable — otherwise every proof about an array would be vacuous because
/// the two lengths could differ.
fn len_term(engine : Engine, name : String) -> @core.Term {
  let key = "len(" + name + ")"
  match engine.len_cache.get(key) {
    Some(id) => @core.Term::Var(id)
    None => {
      let id = fresh(engine, key, @core.Sort::Nat)
      engine.len_cache.set(key, id)
      @core.Term::Var(id)
    }
  }
}
