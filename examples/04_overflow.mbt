// EXPECT proven=0 violated=1 undecided=0
// At the top of the analysis box x = y = 1073741823, so x + y + 2 reaches 2^31
// and wraps negative in 32-bit arithmetic. The tool must not claim the sum is
// positive; it finds that concrete counterexample instead.
fn unbounded_sum(x : Int, y : Int) -> Int {
  if x > 0 && y > 0 {
    assert x + y + 2 > 0
  }
  return 0
}
