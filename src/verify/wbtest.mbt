// End-to-end: source text in, verdict out.
//
// Each case below is a program whose verdict a reader can check by hand, which is
// the only way to know the tool is not just self-consistently wrong.

///|
fn verdicts(source : String) -> Array[String] {
  let report = verify(source)
  report.results.map(fn(r) {
    let head = r.goal.label + " line " + r.goal.span.start.line.to_string()
    match r.outcome {
      Holds => head + ": holds"
      Violated(_, _) => head + ": violated"
      Bounded(detail) => head + ": bounded (" + detail + ")"
      Unknown(detail) => head + ": unknown (" + detail + ")"
    }
  })
}

///|
test "a true assertion is proven" {
  let source =
    "fn f(x : Int) {\n  assert x + 0 == x\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("holds"))
}

///|
test "a false assertion gets a counterexample" {
  let source =
    "fn f(x : Int) {\n  assert x < x\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("violated"))
}

///|
test "a conditional assertion is proven under its condition" {
  let source =
    "fn f(x : Int) {\n  if x > 5 {\n    assert x > 4\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("holds"))
}

///|
test "the else branch carries the negated condition" {
  let source =
    "fn f(x : Int) {\n  if x > 5 {\n    assert x > 4\n  } else {\n    assert x <= 5\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 2)
  for line in got {
    assert_true(line.contains("holds"))
  }
}

///|
test "an unprovable assertion is reported as violated, not as proven" {
  // Nothing constrains x, so x > 100 is false for some inputs.
  let source =
    "fn f(x : Int) {\n  assert x > 100\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("violated"))
}

///|
test "a precondition is proved for every input" {
  let source =
    "require n >= 0\nfn f(n : nat) {\n  assert n >= 0\n}\n"
  let got = verdicts(source)
  // The require holds (n is a nat), and the assertion follows from it.
  assert_eq(got.length(), 2)
  assert_true(got[0].contains("require"))
  assert_true(got[0].contains("holds"))
  assert_true(got[1].contains("holds"))
}

///|
test "a precondition that can fail is not reported as holding" {
  // `n : nat` promises n >= 0, so `n > 0` fails at n = 0. The tool must either
  // produce that counterexample or say it could not decide — it must never
  // report the precondition as proven.
  let source =
    "require n > 0\nfn f(n : nat) {\n  assert 1 == 1\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 2)
  assert_true(got[0].contains("require"))
  assert_false(got[0].contains("holds"))
}

///|
test "a loop without an invariant is reported, never assumed" {
  let source =
    "fn f(n : nat) {\n  let mut i = 0\n  while i < n {\n    i = i + 1\n  }\n  assert i >= 0\n}\n"
  let got = verdicts(source)
  let has_bound = got.any(fn(v) { v.contains("bounded") })
  assert_true(has_bound)
}

///|
test "a loop with a preserving invariant is proved" {
  let source =
    "fn f(n : nat) {\n  let mut i = 0\n  while i < n invariant i >= 0 {\n    i = i + 1\n  }\n  assert i >= 0\n}\n"
  let got = verdicts(source)
  for line in got {
    assert_false(line.contains("violated"))
  }
}

///|
test "parse errors suppress verification entirely" {
  let report = verify("fn f(x : Int) {\n  assert x <\n}\n")
  assert_eq(report.results.length(), 0)
  let errors = parse_errors("fn f(x : Int) {\n  assert x <\n}\n")
  assert_true(errors.length() > 0)
}

///|
test "the proof domain is stated, and wrapping is decided inside it" {
  // The tool proves things over the box `[-2^(w-1), 2^(w-1) - 1]`, and every
  // parameter is assumed to lie in it. Inside that box `x + 1` cannot reach the
  // wrap-around point, so the assertion is provable — and the overflow that would
  // break it at the true 32-bit maximum is outside the domain the tool claims.
  //
  // This case exists to pin both halves of that: the answer is a proof, and the
  // domain is what makes it true.
  let source =
    "fn f(x : Int) {\n  assert x + 1 > x\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("holds"))
}

///|
test "an assertion that fails inside the box is refuted, not proven" {
  // The complement of the case above: a claim that is false *within* the domain
  // must be disproven, which is what makes the proof above meaningful.
    let source =
    "fn f(x : Int) {\n  assert x + 1 > x + 1\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("violated"))
}

///|
test "negative division is not proven by floor-division semantics" {
  // The initial-review counterexample: MoonBit evaluates -1 / 2 to 0, so
  // `0 < 0` is false. A verifier using floor division (where -1 / 2 == -1)
  // reports this false assertion as proven.
  let source =
    "fn f() {\n  assert -1 / 2 < 0\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("violated"))
}

///|
test "negative literal division and remainder follow MoonBit truncation" {
  let source =
    "fn f() {\n  assert -1 / 2 == 0\n  assert -7 / 3 == -2\n  assert -1 % 2 == -1\n  assert -7 % 3 == -1\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 4)
  for line in got {
    assert_true(line.contains("holds"))
  }
}

///|
test "symbolic negative division is checked with truncation" {
  // For x in [-4, 4], x / 2 < 0 is false at x = 0, so it must be refuted.
  let source =
    "fn f(x : Int) {\n  if x >= -4 && x <= 4 {\n    assert x / 2 < 0\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("violated"))
}

///|
test "negative division under a negative precondition is proven" {
  let source =
    "fn f(x : Int) {\n  if x >= -4 && x <= -1 {\n    assert x / 2 <= 0\n    assert x % 2 <= 0\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 2)
  for line in got {
    assert_true(line.contains("holds"))
  }
}

///|
test "a division by a literal keeps the assertion provable" {
  let source =
    "fn f(x : Int) {\n  if x >= 0 {\n    assert x / 2 >= 0\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("holds"))
}

///|
test "a sum that can overflow at a narrow width is not proven positive" {
  // At 8 bits the domain is [-128, 127], so x = y = 64 makes `x + y` wrap to
  // -128 and `x + y > 0` is false. A verifier that ignored wrapping would
  // "prove" this and be wrong. (At the default 32-bit domain [-2^30, 2^30-1]
  // two such values cannot overflow, and there the assertion is genuinely
  // true — which is why this test pins the width explicitly.)
  let source =
    "fn f(x : Int, y : Int) {\n  if x > 0 && y > 0 {\n    assert x + y > 0\n  }\n}\n"
  let report = verify(source, width=8)
  assert_eq(report.results.length(), 1)
  match report.results[0].outcome {
    Holds => abort("wrapping sum was proven positive at 8 bits")
    _ => ()
  }
}

///|
test "a sum with bounded operands is proven positive" {
  // The bounds keep the sum inside the 32-bit range, so no wrap can fire and the
  // linear fragment decides it.
  let source =
    "fn f(x : Int, y : Int) {\n  if x > 0 && y >= 0 && x <= 10 && y <= 1 {\n    assert x + y > 0\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("holds"))
}

///|
test "postconditions are checked at every exit" {
  let source =
    "ensure r >= 0\nfn f(x : Int) {\n  if x > 0 {\n    return x\n  }\n  return 0\n}\n"
  let got = verdicts(source)
  // The postcondition names `r`, which the language cannot reference, so every
  // exit reports an `ensure` obligation as unknown — never silently dropped.
  assert_true(got.length() >= 1)
  for line in got {
    assert_true(line.contains("ensure"))
    assert_true(line.contains("unknown"))
  }
}

///|
test "an assertion after a loop is not proved from pre-loop values" {
  // `i == 0` is false after the loop for n > 0. The earlier engine kept the
  // pre-loop binding `i = 0` after the loop and marked this proven.
  let source =
    "fn f(n : nat) -> Int {\n  let mut i = 0\n  while i < n invariant i >= 0 {\n    i = i + 1\n  }\n  assert i == 0\n  return i\n}\n"
  let got = verdicts(source)
  let assert_lines = got.filter(fn(v) { v.contains("assert") })
  assert_eq(assert_lines.length(), 1)
  assert_true(assert_lines[0].contains("violated"))
}

///|
test "loop preservation is checked on the post-body state" {
  // Invariant i <= 0 is false after one iteration from i = 0, n = 1. The
  // earlier engine evaluated the invariant in the pre-body store, where it was
  // already assumed, and proved preservation vacuously.
  let source =
    "fn f(n : nat) {\n  let mut i = 0\n  while i < n invariant i <= 0 {\n    i = i + 1\n  }\n}\n"
  let got = verdicts(source)
  let preserved = got.filter(fn(v) { v.contains("invariant preserved") })
  assert_eq(preserved.length(), 1)
  assert_true(preserved[0].contains("violated"))
}

///|
test "multiple invariants are conjoined for the entry obligation" {
  // With i = 0, i >= 0 holds but i > 0 fails, so the conjunction fails on
  // entry. Negating the conjunction is a disjunction; negating each conjunct
  // separately (the earlier bug) asked for both to fail and proved it.
  let source =
    "fn f(n : nat) {\n  let mut i = 0\n  while i < n invariant i >= 0 invariant i > 0 {\n    i = i + 1\n  }\n}\n"
  let got = verdicts(source)
  let entry = got.filter(fn(v) { v.contains("invariant on entry") })
  assert_eq(entry.length(), 1)
  assert_true(entry[0].contains("violated"))
}

///|
test "an unsupported assertion is reported as unknown, not skipped" {
  let source =
    "fn f(x : Int) {\n  assert x * x >= 0\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("assert"))
  assert_true(got[0].contains("unknown"))
}

///|
test "a binding from an unsupported expression keeps later assertions visible" {
  let source =
    "fn f(x : Int) {\n  let y = x * x\n  assert y >= 0\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("assert"))
  assert_true(got[0].contains("unknown"))
}

///|
test "an unsupported branch condition still checks assertions inside" {
  let source =
    "fn f(x : Int) {\n  if x * x > 0 {\n    assert x == 0\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("assert"))
  assert_true(got[0].contains("unknown"))
}

///|
test "an assertion after an unverified loop is not proved from stale bindings" {
  let source =
    "fn f(n : nat) -> Int {\n  let mut i = 0\n  while i < n {\n    i = i + 1\n  }\n  assert i == 0\n  return i\n}\n"
  let got = verdicts(source)
  let assert_lines = got.filter(fn(v) { v.contains("assert") })
  assert_eq(assert_lines.length(), 1)
  assert_true(assert_lines[0].contains("unknown"))
}

///|
test "a require condition is assumed by the body" {
  let source =
    "require n > 5\nfn f(n : nat) {\n  assert n > 0\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 2)
  assert_true(got[0].contains("require"))
  assert_true(got[1].contains("assert"))
  assert_true(got[1].contains("holds"))
}

///|
test "division substitution does not refute a satisfiable query" {
  // x = 20 violates the assertion; an unsound rewrite that replaced x / 2 with
  // the lower endpoint 0 used to refute the counterexample query and prove it.
  let source =
    "fn f(x : Int) {\n  if x >= 0 && x <= 100 {\n    assert x / 2 + 1 < 10\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("violated"))
}

///|
test "wrap at the 4-bit boundary is not dropped" {
  // At 4 bits, x = 7 makes x + 1 wrap to -8, so the assertion is false there.
  let source =
    "fn f(x : Int) {\n  assert x + 1 != -8\n}\n"
  let report = verify(source, width=4)
  assert_eq(report.results.length(), 1)
  match report.results[0].outcome {
    Violated(_, _) => ()
    _ => abort("wrap boundary case was not refuted")
  }
}

///|
test "gcd normalisation does not move an inequality boundary" {
  // At x = -1, 2*x + 1 = -1 < 0, so the assertion is false.
  let source =
    "fn f(x : Int) {\n  if x >= -1 && x <= 5 {\n    assert x * 2 + 1 >= 0\n  }\n}\n"
  let got = verdicts(source)
  assert_eq(got.length(), 1)
  assert_true(got[0].contains("violated"))
}
