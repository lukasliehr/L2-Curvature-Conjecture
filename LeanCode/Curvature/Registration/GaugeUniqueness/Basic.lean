import Curvature.Einstein.LocalWave
import Curvature.Einstein.ConeUniqueness
import Curvature.Einstein.CompactSeparation
import Curvature.Registration.CompactInverse
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Comparing coordinate metrics at a compact cap

For `st:registration:gauge-uniqueness` use the four Euclidean Cartesian
directions of the Einstein reduction. The original cap is at time b.
Its image in the harmonic coordinates is at time zero.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Registration.Gauge

open Einstein
open Sobolev (axis Domain)


abbrev Field := X → Sym 4

def cap (b r : ℝ) : Set X := {x | x 0 = b ∧ ‖spacePart x‖ ≤ r}

def cone (b r D δ : ℝ) : Set X :=
  {x | b-δ < x 0 ∧ x 0 ≤ b ∧ ‖spacePart x‖ < r-D*(b-x 0)}

theorem cap_point {b r : ℝ} {y : Domain 3} :
    point b y ∈ cap b r ↔ y ∈ closedBall 0 r := by
  simp [cap,mem_closedBall]

theorem cap_image (b r : ℝ) : cap b r = point b '' (closedBall 0 r) := by
  ext x
  constructor
  · intro hx
    refine ⟨spacePart x,by simpa only [mem_closedBall,dist_zero_right] using hx.2,?_⟩
    rw [← hx.1,point_spacePart]
  · rintro ⟨y,hy,rfl⟩
    exact cap_point.mpr hy

theorem cap_compact (b r : ℝ) : IsCompact (cap b r) := by
  rw [cap_image]
  exact (isCompact_closedBall _ _).image (spacetime.continuous.comp
    (continuous_const.prodMk continuous_id))

end Curvature.Registration.Gauge
