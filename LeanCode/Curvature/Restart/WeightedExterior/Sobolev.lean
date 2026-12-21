import Curvature.Restart.WeightedExterior.Pointwise
import Curvature.Weighted.ExteriorCutoff.Product
import Curvature.Sobolev.ThreeSmooth

/-!
# Compact exterior multipliers and the homogeneous Sobolev estimate

The multiplier and its derivatives vanish outside its support in the
open exterior. This allows application of the full-space inequality
without any assumption on boundary values of the other factor.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior
open RicciCoordinates (Γ part ricci)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Extension.Ball.Density (D₁ D₂ D₁_smul_bound)
open Weighted.ExteriorCutoff (D₁_smooth hessian_at)
open Sobolev (S₃ sobolev_three_smooth)
variable {R Λ M : ℝ} {g k : X → Mat} {n m : X → ℝ} {x : X}

namespace Multiplier
variable (hm : Multiplier R M m)
include hm

theorem product_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hf : ContDiffOn ℝ ∞ f (exterior R)) : ContDiff ℝ ∞ (m • f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ exterior R
  · have hh := (exterior R).isOpen.mem_nhds hx
    exact (hm.smooth.contDiffAt hh).smul (hf.contDiffAt hh)
  · have hs : tsupport (m • f) ⊆ exterior R := (tsupport_smul_subset_left _ _).trans hm.support
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))

theorem product_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E}
    (hf : ContinuousOn f (exterior R)) (p : ℝ≥0∞) : MemLp (m • f) p (vol (exterior R)) := by
  have hc : Continuous (m • f) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ exterior R
    · have hh := (exterior R).isOpen.mem_nhds hx
      exact (hm.smooth.continuousOn.continuousAt hh).smul (hf.continuousAt hh)
    · have hs : tsupport (m • f) ⊆ exterior R := (tsupport_smul_subset_left _ _).trans hm.support
      exact continuousAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))
  exact (hc.memLp_of_hasCompactSupport hm.compact.smul_right).restrict _

theorem six {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hn : 0 ≤ M)
    {f : X → E} (hf : ContDiffOn ℝ ∞ f (exterior R)) :
    lp (exterior R) (m • f) 6 ≤ ENNReal.ofReal S₃ *
      (lp (exterior R) (m • D₁ f) 2 + ENNReal.ofReal M * lp (exterior R) f 2) := by
  have hh := hm.product_smooth hf
  have hs : Function.support (D₁ (m • f)) ⊆ (exterior R : Set X) := by
    intro x hx
    by_contra hn
    have hz : (m • f) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h =>
      hn (hm.support (tsupport_smul_subset_left _ _ h))
    exact hx (by simp [D₁,hz.fderiv_eq,Extension.Ball.Density.first]; rfl)
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    ((sobolev_three_smooth (hh.of_le (by simp)) hm.compact.smul_right).trans
      (mul_le_mul_right ?_ _))
  change eLpNorm (D₁ (m • f)) 2 volume ≤ _
  rw [← eLpNorm_restrict_eq_of_support_subset hs]
  have h₁ := (hm.product_mem (D₁_smooth hf).continuousOn 2).1
  have h₂ : AEStronglyMeasurable f (vol (exterior R)) := hf.continuousOn.aestronglyMeasurable (exterior R).isOpen.measurableSet
  have hb : ∀ᵐ x ∂vol (exterior R),
      ‖D₁ (m • f) x‖ ≤ (fun x => ‖(m • D₁ f) x‖) x + M * ‖f x‖ := by
    filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
    have h := (exterior R).isOpen.mem_nhds hx
    refine (D₁_smul_bound (hm.smooth.contDiffAt h) (hf.contDiffAt h)).trans ?_
    rw [Pi.smul_apply',norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((D_one m x).symm.trans_le (hm.gradient x hx)) (norm_nonneg _))
  have ha := eLpNorm_add_le h₁.norm (h₂.norm.const_smul M) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [eLpNorm_norm,eLpNorm_const_smul,eLpNorm_norm] at ha
  rw [Real.enorm_of_nonneg hn] at ha
  exact (eLpNorm_mono_ae (g := (fun x => ‖(m • D₁ f) x‖) + M • fun x => ‖f x‖)
    (hb.mono fun _ hx => hx.trans (Real.le_norm_self _))).trans ha

end Multiplier
end Curvature.Restart.Exterior
