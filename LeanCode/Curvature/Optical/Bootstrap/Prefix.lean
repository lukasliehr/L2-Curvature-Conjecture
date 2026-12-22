import Curvature.Optical.Bootstrap.Prefix.Positive
import Curvature.Optical.Bootstrap.Prefix.Zero

/-!
# Inputs on a sharp optical prefix

Definition `st:fd112-2:prefix`. The two profiles and the comparison
constant are fixed before the family. The singleton alternative uses
specified ambient germs. On a positive interval all time derivatives
are taken within the interval, including at the upper and lower caps.
-/

open Set

namespace Curvature.Optical.Bootstrap

structure Prefix (C : Sharp.Cutoff) (p : Heat.Profiles) (K₀ h η s : ℝ) where
  one : 1 ≤ K₀
  ray : h ∈ Icc 0 1
  size : η ∈ Icc 0 1
  time : s ∈ Icc 0 1
  positive : 0 < s → Positive p K₀ h η s
  singleton : s = 0 → Zero p K₀ η

end Curvature.Optical.Bootstrap
