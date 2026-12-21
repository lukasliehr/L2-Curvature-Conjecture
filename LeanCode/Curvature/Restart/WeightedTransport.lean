import Curvature.Restart.WeightedTransport.Integral
import Curvature.Restart.WeightedTransport.Lower
import Curvature.Restart.WeightedExterior

/-!
# Differentiated normal equations on the exterior

Lemma 133.14 (`st:fd204-2:weighted-transport`). The identities
`Evolution.has_dtH` and `Evolution.has_dtK` hold up to the initial
face. For each slice and multiplier, the differentiated constraint
and the lapse estimate control all four errors in the same norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci grad hess gauge Q axis Bidegree)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency true

open Transport

def transportCost (Λ M : ℝ) : ℝ≥0∞ :=
  4 * ENNReal.ofReal (scale Λ M) * (1 + cost Λ M)

theorem transportCost_lt_top (Λ M : ℝ) : transportCost Λ M < ⊤ := by
  have := cost_lt_top Λ M
  unfold transportCost
  finiteness

namespace Slice
variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

theorem error_estimate (h : Slice R Λ M g k n) (hm : Multiplier R M m) :
    lp (exterior R) (fun x => m x * error g k n x) 2 ≤
      (1 + cost Λ M) * Z g k m R := by
  rw [add_mul,one_mul]
  exact (error_integral h hm).trans (add_le_add le_rfl
    ((add_le_add le_add_self le_rfl).trans (h.estimate hm)))

end Slice

namespace Evolution
variable {R Λ M b t : ℝ} {g k : ℝ → X → Mat} {n : ℝ → X → ℝ} {x : X}
    (h : Evolution R Λ M b g k n) (ht : t ∈ Ico 0 b) (hx : x ∈ exterior R)

include h ht

theorem transport {m : X → ℝ} (hm : Multiplier R M m) :
    lp (exterior R) (fun x => m x • Farray (k t) (n t) x) 2 +
      lp (exterior R) (fun x => m x • Garray (g t) (k t) (n t) x) 2 +
      lp (exterior R) (fun x => m x • Varray (g t) (n t) x) 2 +
      lp (exterior R) (fun x => m x • 𝒟array (g t) (k t) x) 2 ≤
      transportCost Λ M * Z (g t) (k t) m R := by
  have he := (h.slice t ht).estimate hm
  rw [transportCost,mul_assoc (4 * _),add_mul,one_mul]
  exact (h.integral ht hm).trans (mul_le_mul_right
    (add_le_add le_rfl ((add_le_add le_add_self le_rfl).trans he)) _)

end Evolution
end Curvature.Restart.Exterior
