import Curvature.Einstein.Frozen.Classical
import Curvature.Einstein.Frozen.Sobolev

/-!
# First-order form of the frozen wave equation

Definition `st:einstein-a:frozen-system` uses `Einstein.Frozen.system`
with the continuous linear operators `A₀`, `A`, `B` on the Euclidean state.
`rows_iff` identifies the individual equations. The classical reduction
is `reduction_open` and `frozen_iff`, and the Sobolev version is `reduction_L2`.
-/
