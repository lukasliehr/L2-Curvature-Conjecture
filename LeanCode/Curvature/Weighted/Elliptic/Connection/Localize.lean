import Curvature.Weighted.Elliptic.Connection.Cutoff
import Curvature.Weighted.Elliptic.Connection.Matrix
import Curvature.Weighted.MetricGradients

/-!
# Localizing a whole smooth array on an exterior chart

For `st:fe016-1:connection`, the weak derivatives of the cutoff
extension are the ordinary ones. Interpolating on the entire space
first gives the weighted L³ estimate on every outer plateau.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real

noncomputable section

namespace Curvature.Weighted.Elliptic.Far
open Sobolev (axis Gradient S₃)
open Extension.Ball.Density (D₁)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E} {m : X → ℝ} {a b R : ℝ}

def derivativeCost := ENNReal.ofReal ((1+√2)*S₃) ^ (1/2:ℝ)

theorem derivativeCost_finite : derivativeCost < ⊤ :=
  ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top

theorem derivative_three (hf : MemWeighted ⊤ 2 (-1/2) f) (hs : ContDiff ℝ ∞ f) :
    eLpNorm (powWeight (1/2) (D₁ f)) 3 volume ≤ derivativeCost * weightedNorm ⊤ 2 (-1/2) f := by
  obtain ⟨hb,_,_,ha,h₂,_,_,h₆⟩ := hf.metric_gradients
  have hw : gradient ⊤ f =ᵐ[volume] D₁ f := by
    rw [← vol_top]
    refine (hf.1.of_le (by decide : 1 ≤ 2)).gradient_unique ?_
    exact ⟨(hf.1.localL2.locallyIntegrable),fun i =>
      Sobolev.directional_weak (hs.of_le (m := ((1:ℕ) : ℕ∞ω)) (by simp)).contDiffOn
        (vs := [axis i]) (by simp)⟩
  have h₂' : MemLp (powWeight (1-1) (ordered ⊤ 1 f)) 2 := by
    simpa only [sub_self,powWeight_zero] using h₂
  have h₆' : MemLp (powWeight 1 (ordered ⊤ 1 f)) 6 := by rwa [powWeight_one]
  have hi := powWeight_interpolate (r := 3) (θ := 1/2) h₂' h₆'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [ENNReal.ofReal_ofNat,show (1:ℝ)-1/2 = 1/2 by norm_num,sub_self,powWeight_zero,
    powWeight_one] at hi
  have he : eLpNorm (powWeight (1/2) (D₁ f)) 3 volume =
      eLpNorm (powWeight (1/2) (ordered ⊤ 1 f)) 3 volume := by
    refine eLpNorm_congr_norm_ae ?_
    filter_upwards [hw] with x hx
    rw [powWeight_norm,powWeight_norm,← hx,gradient_eq_ordered]
  rw [he]
  refine hi.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hb (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow ha (by norm_num : (0:ℝ) ≤ 1/2))).trans_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),mul_left_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2 = 1 by norm_num,ENNReal.rpow_one]
  rfl

def patch (m : X → ℝ) (R : ℝ) (f : X → E) :=
  (exterior R : Set X).indicator (fun x => rescale m R x • f x)

namespace Profile
variable (h : Profile m a b) (hR : 1 ≤ R)
include h hR

omit [FiniteDimensional ℝ E] in
theorem patch_eq {x : X} (hx : x ∈ exterior (R*b)) : patch m R f x = f x := by
  change R*b < ‖x‖ at hx
  have hr := zero_lt_one.trans_le hR
  have hy : x ∈ (exterior R : Set X) :=
    (lt_mul_of_one_lt_right hr (h.inner.trans h.order)).trans hx
  rw [patch,indicator_of_mem hy,h.plateau hR hx.le,one_smul]

omit [FiniteDimensional ℝ E] in
theorem patch_smooth (hf : ContDiffOn ℝ ∞ f (exterior R)) : ContDiff ℝ ∞ (patch m R f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ exterior R
  · have hm : ContDiff ℝ ∞ (rescale m R) :=
      h.smooth.comp (show ContDiff ℝ ∞ (fun x : X => R⁻¹ • x) by fun_prop)
    have ho := (exterior R).isOpen.mem_nhds hx
    refine (hm.contDiffAt.smul (hf.contDiffAt ho)).congr_of_eventuallyEq ?_
    filter_upwards [ho] with y hy using indicator_of_mem hy _
  · have ht : ‖x‖ < R*a := (le_of_not_gt hx).trans_lt
      (lt_mul_of_one_lt_right (zero_lt_one.trans_le hR) h.inner)
    refine contDiffAt_const (c := (0 : E)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (Iio_mem_nhds ht)] with y hy
    by_cases h' : y ∈ (exterior R : Set X) <;> simp [patch,h',h.vanish hR hy.le]

theorem patch_bound (hf : MemWeighted (exterior R) 2 (-1/2) f) :
    MemWeighted ⊤ 2 (-1/2) (patch m R f) ∧
    weightedNorm ⊤ 2 (-1/2) (patch m R f) ≤ localization m * weightedNorm (exterior R) 2 (-1/2) f := by
  have hm : ContDiff ℝ ∞ (rescale m R) :=
    h.smooth.comp (show ContDiff ℝ ∞ (fun x : X => R⁻¹ • x) by fun_prop)
  have hc : bound m < ⊤ := by
    have hu := h.localization_finite
    exact lt_of_le_of_lt (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr
      (by have : 1 ≤ √10 := Real.one_le_sqrt.mpr (by norm_num); linarith : 1 ≤ 4*√10))) hu
  obtain ⟨hu,hb⟩ := Multiplier.weighted_multiplier hf hm.contDiffOn le_rfl
    ((h.scaled_cost hR).trans_lt hc)
  let F := {x : X | R*a ≤ ‖x‖}
  have hF : IsClosed F := isClosed_le continuous_const continuous_norm
  have hs : F ⊆ (exterior R : Set X) := fun x hx =>
    (lt_mul_of_one_lt_right (zero_lt_one.trans_le hR) h.inner).trans_le hx
  have hz : (fun x => rescale m R x • f x) =ᵐ[volume.restrict ((exterior R : Set X) \ F)] 0 := by
    filter_upwards [ae_restrict_mem ((exterior R).isOpen.measurableSet.diff hF.measurableSet)]
      with x hx
    rw [h.vanish hR (lt_of_not_ge hx.2).le,zero_smul,Pi.zero_apply]
  obtain ⟨hm',he⟩ := weighted_extend_closed hu hF hs hz
  exact ⟨hm',he.trans_le (hb.trans (mul_le_mul_left (mul_le_mul_right (h.scaled_cost hR) _) _))⟩

theorem exterior_bounds (hf : MemWeighted (exterior R) 2 (-1/2) f)
    (hs : ContDiffOn ℝ ∞ f (exterior R)) :
    let N := localization m * weightedNorm (exterior R) 2 (-1/2) f
    (∀ x ∈ exterior (R*b), ‖powWeight (1/2) f x‖ₑ ≤ pointConstant (-1/2) * N) ∧
    eLpNorm (powWeight (1/2) (D₁ f)) 3 (vol (exterior (R*b))) ≤ derivativeCost * N := by
  obtain ⟨hg,hb⟩ := h.patch_bound hR hf
  have hc := h.patch_smooth hR hs
  constructor
  · intro x hx
    have hp := (hg.pointwise_bound hc.continuous x).trans (mul_le_mul_right hb _)
    rw [powWeight,h.patch_eq hR hx,show -(-1/2:ℝ) = 1/2 by norm_num] at hp
    exact hp
  · have he : powWeight (1/2) (D₁ f) =ᵐ[vol (exterior (R*b))]
        powWeight (1/2) (D₁ (patch m R f)) := by
      filter_upwards [ae_restrict_mem (exterior (R*b)).isOpen.measurableSet] with x hx
      have hh : patch m R f =ᶠ[𝓝 x] f :=
        ((exterior (R*b)).isOpen.eventually_mem hx).mono fun _ => h.patch_eq hR
      rw [powWeight,powWeight,D₁,D₁,hh.fderiv_eq]
    rw [eLpNorm_congr_ae he]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((derivative_three hg hc).trans (mul_le_mul_right hb _))

end Profile
end Curvature.Weighted.Elliptic.Far
