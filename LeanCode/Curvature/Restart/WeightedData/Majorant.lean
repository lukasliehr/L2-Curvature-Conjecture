import Curvature.Restart.WeightedData.Budget
import Curvature.Restart.WeightedData.Size

/-!
# Integrable square majorant on each time slice

The only global term without a compact factor is the given
L² bound for the spatial derivative of k.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def squareMajorant (g k : X → Mat) (n m : X → ℝ) (x : X) :=
  ζ m x ^ 2 * Wsq g k x + (m x * error g k n x)^2 + ‖D 1 k x‖^2

private theorem sum_square (a b c d e : ℝ) :
    (a+b+c+d+e)*(a+b+c+d+e) ≤ 5 * (a^2+b^2+c^2+d^2+e^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (c-d),sq_nonneg (c-e),
    sq_nonneg (d-e)]

theorem square_le (g k : X → Mat) (n m : X → ℝ) (x : X) :
    budget g k n m x * budget g k n m x ≤ 5 * squareMajorant g k n m x := by
  unfold budget
  refine (sum_square _ _ _ _ _).trans ?_
  unfold squareMajorant Wsq Usq
  rw [← sub_nonneg]
  ring_nf
  positivity

def sumCost (Λ M B : ℝ) :=
  1 + 12 * (1 + cost Λ M).toReal ^ 2 + B^2

theorem sumCost_nonneg (Λ M B : ℝ) : 0 ≤ sumCost Λ M B := by unfold sumCost; positivity

variable {R Λ M B : ℝ} {g k : X → Mat} {n m : X → ℝ}

namespace Slice
variable (h : Slice R Λ M g k n) (hm : Multiplier R M m)
include h hm

theorem error_mem :
    MemLp (fun x => m x * error g k n x) 2 (vol (exterior R)) := by
  have hd : ContinuousOn (depth g k n) (exterior R) :=
    (((D_continuous h.g_smooth 2).norm.add (D_continuous h.k_smooth 1).norm).add
      (D_continuous h.n_smooth 2).norm)
  have he : ContinuousOn (error g k n) (exterior R) :=
    hd.add (h.continuous_u.mul (h.continuous_u.add h.continuous_v))
  exact hm.product_mem he 2

theorem majorant_integral (hB : 0 ≤ B)
    (hK : lp (exterior R) (D 1 k) 2 ≤ ENNReal.ofReal B) :
    Integrable (squareMajorant g k n m) (vol (exterior R)) ∧
    (∫ x, squareMajorant g k n m x ∂vol (exterior R)) ≤
      sumCost Λ M B * (1 + sizeSq R g k m) := by
  have h₀ := integrable_sizeSq h.g_smooth h.k_smooth hm
  have h₁ := (h.error_mem hm).integrable_sq
  have hk : MemLp (fun x => ‖D 1 k x‖) 2 (vol (exterior R)) :=
    (show MemLp (D 1 k) 2 (vol (exterior R)) from
      ⟨(D_continuous h.k_smooth 1).aestronglyMeasurable (exterior R).isOpen.measurableSet,
        hK.trans_lt ENNReal.ofReal_lt_top⟩).norm
  have h₂ := hk.integrable_sq
  have h₃ := (h₀.add h₁).add h₂
  refine ⟨h₃,?_⟩
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,(cost_lt_top Λ M).ne⟩)
    (h.finite_Z hm).ne) (h.error_estimate hm)
  rw [ENNReal.toReal_mul] at ht
  have hs := pow_le_pow_left₀ ENNReal.toReal_nonneg ht 2
  rw [mul_pow] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_left (Z_bound h.g_smooth h.k_smooth hm)
    (sq_nonneg _))
  have hk' : (lp (exterior R) (fun x => ‖D 1 k x‖) 2).toReal ≤ B := by
    rw [lp,eLpNorm_norm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hK).trans_eq (ENNReal.toReal_ofReal hB)
  unfold squareMajorant
  erw [integral_add (h₀.add h₁) h₂,integral_add h₀ h₁,
    ← square_real (h.error_mem hm),← square_real hk]
  change sizeSq R g k m + _ + _ ≤ _
  unfold sumCost
  have hy := sizeSq_nonneg R g k m
  nlinarith only [hu,pow_le_pow_left₀ ENNReal.toReal_nonneg hk' 2,hy,
    mul_nonneg (sq_nonneg B) hy]

end Slice
end Curvature.Restart.Exterior
