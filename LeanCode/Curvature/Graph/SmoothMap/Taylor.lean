import Curvature.Graph.SmoothMap.Norms

/-!
# Pointwise Taylor estimates with a linear factor

Multiplication by the length of the direction is retained in the
majorant. On the slope row this allows the factor measured in L³
to be kept until the weighted L² estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}
open Asymptotics

theorem quadratic_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x : E} {M : ℝ}
    (h : ∀ᶠ h in 𝓝 (0:E), ‖f (x+h) - f x - L h‖ ≤ M * ‖h‖ ^ 2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_norm_pow_id one_lt_two)
  refine isBigO_iff.mpr ⟨M,?_⟩
  exact h.mono fun y hy => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hy

private theorem taylor_base {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Jet → F} {a b : Jet} {m : ℝ} (hc : Convex ℝ V) (ha : a ∈ V) (hb : b ∈ V)
    (hf : ∀ v ∈ V, ContDiffAt ℝ ∞ f v)
    (hm : ∀ v ∈ V, ‖iteratedFDeriv ℝ 2 f v‖ ≤ m) :
    ‖f b - f a - fderiv ℝ f a (b-a)‖ ≤ m * ‖b-a‖ ^ 2 := by
  have hn := (norm_nonneg _).trans (hm a ha)
  have hd (v) (hv : v ∈ V) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ m := by
    have h₀ := hm v hv
    rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at h₀
    exact h₀
  let S := V ∩ Metric.closedBall a ‖b-a‖
  have hs : Convex ℝ S := hc.inter (convex_closedBall _ _)
  have he (v) (hv : v ∈ S) : ‖fderiv ℝ f v - fderiv ℝ f a‖ ≤ m * ‖b-a‖ :=
    (hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hf z hz).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞:ℕ∞ω))).differentiableAt (by simp))
      hd ha hv.1).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hv.2)
        hn)
  have hr := hs.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf z hz.1).differentiableAt (by simp)) he
    ⟨ha,Metric.mem_closedBall_self (norm_nonneg _)⟩
    ⟨hb,by rw [Metric.mem_closedBall,dist_eq_norm]⟩
  rw [sq,← mul_assoc]
  exact hr

theorem taylor_operator {f : Jet → B →L[ℝ] G} {a b : Jet} {h : B} {m : ℝ}
    (hc : Convex ℝ V) (ha : a ∈ V) (hb : b ∈ V)
    (hf : ∀ v ∈ V, ContDiffAt ℝ ∞ f v)
    (hm : ∀ v ∈ V, ‖iteratedFDeriv ℝ 2 f v‖ * ‖h‖ ≤ m) :
    ‖f b h - f a h - fderiv ℝ f a (b-a) h‖ ≤ m * ‖b-a‖ ^ 2 := by
  have hn := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hm a ha)
  by_cases hh : h = 0
  · rw [hh,map_zero,map_zero,map_zero,sub_zero,sub_zero,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hh
  have hr := taylor_base (f := f) (m := m / ‖h‖) hc ha hb hf
    (fun v hv => (le_div_iff₀ hp).mpr (hm v hv))
  change ‖(f b - f a - fderiv ℝ f a (b-a)) h‖ ≤ _
  refine ((f b - f a - fderiv ℝ f a (b-a)).le_of_opNorm_le hr h).trans_eq ?_
  field_simp

theorem variation_operator {f : Jet → B →L[ℝ] G} {a b : Jet} {h : B} {m : ℝ}
    (hc : Convex ℝ V) (ha : a ∈ V) (hb : b ∈ V)
    (hf : ∀ v ∈ V, ContDiffAt ℝ ∞ f v)
    (hm : ∀ v ∈ V, ‖iteratedFDeriv ℝ 1 f v‖ * ‖h‖ ≤ m) :
    ‖f b h - f a h‖ ≤ m * ‖b-a‖ := by
  have hn := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hm a ha)
  by_cases hh : h = 0
  · rw [hh,map_zero,map_zero,sub_zero,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr hh
  have hd (v) (hv : v ∈ V) : ‖fderiv ℝ f v‖ ≤ m / ‖h‖ := by
    have h₀ := hm v hv
    rw [norm_iteratedFDeriv_one] at h₀
    exact (le_div_iff₀ hp).mpr h₀
  have he := hc.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hf z hz).differentiableAt (by simp)) hd ha hb
  change ‖(f b - f a) h‖ ≤ _
  refine ((f b - f a).le_of_opNorm_le he h).trans_eq ?_
  field_simp

end Curvature.Graph.SmoothMap
