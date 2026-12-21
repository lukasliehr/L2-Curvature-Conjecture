import Curvature.Restart.WeightedTransport.Arrays
import Curvature.Restart.WeightedTransport.Inverse

/-!
# Lower order terms in the annular energy

Give simultaneous estimates on every entry of the inverse metric
evolution, the spatial metric gradient evolution, and the original
evolution equation for k.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency true

open Transport

def transportLowCost (Λ M : ℝ) :=
  max (expanded_array Λ M).choose (max (2*M) (2*Λ^2*M))

theorem transportLowCost_nonneg (Λ M : ℝ) : 0 ≤ transportLowCost Λ M :=
  (expanded_array Λ M).choose_spec.1.trans (le_max_left _ _)

namespace Evolution
variable {R Λ M b t : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {x : X}
    (h : Evolution R Λ M b g k n) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)

include h ht hx

theorem dtK_entry_le (i j : Idx) :
    |derivWithin (fun s => k s x i j) (Ici 0) t| ≤
      transportLowCost Λ M * error (g t) (k t) (n t) x := by
  let z : Sample Λ M := ⟨R,g t,k t,n t,x,h.slice t ht,hx⟩
  let v : Array2 := WithLp.toLp 2 fun a => expanded z.g z.k z.n a.1 a.2 z.x
  have he := (expanded_array Λ M).choose_spec.2 z
  rw [h.expanded_dt ht hx]
  exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le v (i,j))).trans
    ((le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (E_nonneg z))))

theorem dtDg_entry_le (p i j : Idx) :
    |derivWithin (fun s => K (g s) p i j x) (Ici 0) t| ≤
      transportLowCost Λ M * (‖k t x‖ + ‖D 1 (k t) x‖) :=
  (h.dtDg_bound ht hx p i j).trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))

theorem dtInverse_le (i j : Idx) :
    |2*n t x * ((g t x)⁻¹ * k t x * (g t x)⁻¹) i j| ≤ transportLowCost Λ M :=
  (h.dtInverse_bound ht hx i j).trans ((le_max_right _ _).trans (le_max_right _ _))

end Evolution
end Curvature.Restart.Exterior
