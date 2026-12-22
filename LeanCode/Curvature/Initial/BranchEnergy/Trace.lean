import Curvature.Initial.BranchEnergy.Path

/-!
# Endpoint trace of the inhomogeneous correction

The order-zero velocity and the order-one value split the two
half-order weights in the squared norm. Integrate the resulting
inequality up to each time, including the upper endpoint.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.BranchEnergy
open PlanarHeat (I measure l2 mem)
open Sobolev (Hs weight_pos)
open ForcedStrip.Norms (Horizontal)
attribute [local instance 50] InnerProductSpace.complexToReal

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 480000

theorem split (x y : Strong) :
    ⟪(down (1/2)) x,(down (1/2)) y⟫_ℝ ≤ ‖(down 1) x‖ * ‖(down 0) y‖ := by
  have he : ⟪(down (1/2)) x,(down (1/2)) y⟫_ℂ = ⟪((down 1) x).stored,((down 0) y).stored⟫_ℂ := by
    change ⟪((down (1/2)) x).stored,((down (1/2)) y).stored⟫_ℂ = _
    rw [L2.inner_def,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Hs.lower_stored (by norm_num : (1:ℝ)/2 ≤ 3) x,
      Hs.lower_stored (by norm_num : (1:ℝ)/2 ≤ 3) y,
      Hs.lower_stored (by norm_num : (1:ℝ) ≤ 3) x,
      Hs.lower_stored (by norm_num : (0:ℝ) ≤ 3) y] with ξ h₁ h₂ h₃ h₄
    simp only [down,h₁,h₂,h₃,h₄,← Complex.coe_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,← Real.rpow_add (weight_pos ξ)]
    norm_num
  rw [real_inner_eq_re_inner ℂ,he]
  exact re_inner_le_norm _ _

namespace Path
variable {r : ℝ} (p : Path r)

theorem at_time (hz : p.val (-2) = 0) {t : ℝ} (ht : t ∈ I r) :
    ‖(down (1/2)) (p.val t)‖^2 ≤ 2 * p.bulk 1 * p.rate 0 := by
  let mid := (down (1/2)).restrictScalars ℝ
  let u := fun s => ‖mid (p.val s)‖^2
  let d := fun s => 2 * ⟪mid (p.val s),mid (p.dt s)⟫_ℝ
  have hu : ContinuousOn u (I r) := (mid.continuous.comp_continuousOn p.cont).norm.pow 2
  have hd : ContinuousOn d (I r) := continuousOn_const.mul
    ((mid.continuous.comp_continuousOn p.cont).inner (mid.continuous.comp_continuousOn p.jet))
  have hder (s) (hs : s ∈ I r) : HasDerivWithinAt u (d s) (I r) s :=
    (mid.hasFDerivAt.comp_hasDerivWithinAt s (p.has s hs)).norm_sq
  have hm : Icc (-2) t ⊆ I r := Icc_subset_Icc_right ht.2
  have he := Parabolic.integral_continuous_derivative ht.1 hm hu hd hder
  rw [show u (-2) = 0 by simp [u,hz],sub_zero,intervalIntegral.integral_of_le ht.1,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at he
  change u t ≤ _
  rw [← he,mul_assoc]
  have hi := (mem (p.low_cont 1)).norm.integrable_mul (mem (p.low_jet 0)).norm
  have hμ : (volume : Measure ℝ).restrict (Icc (-2) t) ≤ measure r :=
    Measure.restrict_mono_set _ hm
  refine le_trans (integral_mono_ae
    ((hd.mono hm).integrableOn_compact isCompact_Icc) ((hi.mono_measure hμ).const_mul 2)
    (.of_forall fun s => mul_le_mul_of_nonneg_left (split _ _) (by norm_num))) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((integral_mono_measure hμ
    (.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi).trans
    (l2_product (p.low_cont 1) (p.low_jet 0))) (by norm_num)

theorem trace (hr : -2 ≤ r) (hz : p.val (-2) = 0) :
    p.top (1/2) ≤ p.bulk 1 + p.rate 0 := by
  refine sup_le hr fun t ht => ?_
  exact le_of_sq_le_sq ((p.at_time hz ht).trans (by
    nlinarith only [sq_nonneg (p.bulk 1),sq_nonneg (p.rate 0)]))
    (add_nonneg (p.bulk_nonneg 1) (p.rate_nonneg 0))

end Path
end Curvature.Initial.BranchEnergy
