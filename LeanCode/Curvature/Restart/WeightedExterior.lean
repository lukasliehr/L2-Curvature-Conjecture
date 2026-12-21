import Curvature.Restart.WeightedExterior.Integral

/-!
# Lapse Hessian with a compact multiplier

Lemma 133.11 (`st:fm204-2:weighted-exterior`). The cost is fixed
solely by the ellipticity and size bounds. No size of the support,
and no higher derivative of the multiplier, enters the estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


def cost (Λ M : ℝ) : ℝ≥0∞ :=
  lowCost M + lowCost M * ENNReal.ofReal M +
    ENNReal.ofReal (Real.sqrt (gain Λ M)) *
      (ENNReal.ofReal M + lowCost M * ENNReal.ofReal M)

theorem cost_lt_top (Λ M : ℝ) : cost Λ M < ⊤ := by
  unfold cost
  have := lowCost_lt_top M
  finiteness

variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Slice
variable (h : Slice R Λ M g k n)
include h

variable (hm : Multiplier R M m)
include hm

theorem finite_Z : Z g k m R < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    (hm.product_mem (D_continuous h.g_smooth 2) 2).2⟩,
    (hm.product_mem (D_continuous h.k_smooth 1) 2).2⟩

theorem source_bound : lp (exterior R) (source g k m n) 2 ≤
    (ENNReal.ofReal M + lowCost M * ENNReal.ofReal M) * Z g k m R := by
  have hu := hm.smooth.continuousOn.mul h.continuous_u
  have hs : AEStronglyMeasurable (fun x => m x * u g k x * (u g k x + v n x))
      (vol (exterior R)) :=
    (hu.mul (h.continuous_u.add h.continuous_v)).aestronglyMeasurable
      (exterior R).isOpen.measurableSet
  rw [add_mul]
  exact (eLpNorm_add_le h.v_mem.1 hs (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (add_le_add (h.v_two.trans (le_mul_of_one_le_right zero_le
      (le_self_add.trans le_self_add))) (h.quadratic hm))

theorem estimate :
    lp (exterior R) (fun x => m x * u g k x) 6 +
      lp (exterior R) (fun x => m x * u g k x * (u g k x + v n x)) 2 +
      lp (exterior R) (fun x => m x • D 2 n x) 2 ≤ cost Λ M * Z g k m R := by
  rw [cost,add_mul,add_mul,mul_assoc (ENNReal.ofReal (Real.sqrt _))]
  exact add_le_add (add_le_add (h.six hm) (h.quadratic hm))
    ((h.gain_norm hm).trans (mul_le_mul_right (h.source_bound hm) _))

end Slice
end Curvature.Restart.Exterior
