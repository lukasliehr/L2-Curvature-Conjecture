import Curvature.Harmonic.Mixed
import Curvature.Geometry.Atlas

/-!
# Perturbations on a coordinate ball

For `st:fd019-3:local-gluing`, mixed convergence controls the operator
norm of the derivative error. A lower distance bound on the ball then
gives the same lower bound for the differential at its centre.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

namespace Mixed

open LimitNotation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set X} {f : ℕ → X → E} {u : X → E}

theorem uniform (h : Mixed O f u) : TendstoUniformlyOn f u atTop O := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [(h.sup 0 (by decide)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))]
    with n hn x hx
  have he : ‖classicalArray 0 (f n - u) x‖ₑ < ENNReal.ofReal δ :=
    lt_of_le_of_lt (le_iSup₂_of_le x hx le_rfl) hn
  rwa [← ofReal_norm,classicalArray_zero,Pi.sub_apply,← dist_eq_norm,
    ENNReal.ofReal_lt_ofReal_iff hδ,dist_comm] at he

private theorem derivative_le (f : X → E) (x : X) :
    ‖fderiv ℝ f x‖ ≤ 3 * ‖classicalArray 1 f x‖ := by
  have hc (i : Fin 3) : ‖fderiv ℝ f x (Sobolev.axis i)‖ ≤ ‖classicalArray 1 f x‖ := by
    have h := PiLp.norm_apply_le (classicalArray 1 f x) (fun _ => i)
    simpa only [classicalArray,WithLp.ofLp_toLp,Weighted.directions,List.ofFn_succ,
      List.ofFn_zero,List.map_cons,List.map_nil,Sobolev.directional,Sobolev.axis] using h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, ‖v‖ * ‖classicalArray 1 f x‖ := Finset.sum_le_sum fun i _ => by
      rw [map_smul,norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (hc i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

theorem derivative_bound (h : Mixed O f u) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (f n - u) x‖ ≤ δ := by
  filter_upwards [(h.sup 1 (by decide)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ/3)))] with n hn x hx
  have he : ‖classicalArray 1 (f n - u) x‖ₑ < ENNReal.ofReal (δ/3) :=
    lt_of_le_of_lt (le_iSup₂_of_le x hx le_rfl) hn
  rw [← ofReal_norm,ENNReal.ofReal_lt_ofReal_iff (by positivity)] at he
  exact (derivative_le _ _).trans (by linarith)

end Mixed

namespace LocalGluing

variable {w : X} {κ C : ℝ} {f h : X → X}

theorem perturbation_lower (hl : ∀ u ∈ ball w κ, ∀ v ∈ ball w κ,
    2*C * dist u v ≤ dist (h u) (h v))
    (hd : ∀ u ∈ ball w κ, DifferentiableAt ℝ (f-h) u)
    (hb : ∀ u ∈ ball w κ, ‖fderiv ℝ (f-h) u‖ ≤ C) :
    ∀ u ∈ ball w κ, ∀ v ∈ ball w κ, C * dist u v ≤ dist (f u) (f v) := by
  intro u hu v hv
  have he := (convex_ball w κ).norm_image_sub_le_of_norm_fderiv_le hd hb hv hu
  have ht := norm_sub_norm_le (h u - h v) (f u - f v)
  rw [norm_sub_rev (h u - h v) (f u - f v),sub_sub_sub_comm] at ht
  simp only [Pi.sub_apply] at he
  have hh := hl u hu v hv
  rw [dist_eq_norm,dist_eq_norm] at hh ⊢
  linarith

theorem invertible_of_lower (hκ : 0 < κ) (hC : 0 < C) (hf : DifferentiableAt ℝ f w)
    (hl : ∀ u ∈ ball w κ, ∀ v ∈ ball w κ, C * dist u v ≤ dist (f u) (f v)) :
    (fderiv ℝ f w).IsInvertible ∧ ‖(fderiv ℝ f w).inverse‖ ≤ C⁻¹ := by
  have hd (v : X) : C * ‖v‖ ≤ ‖fderiv ℝ f w v‖ := by
    apply ge_of_tendsto (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.norm
    have ht : Tendsto (fun t : ℝ => w + t • v) (𝓝[>] 0) (𝓝 w) := by
      simpa using! (show Continuous (fun t : ℝ => w + t • v) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin, ht.eventually (ball_mem_nhds w hκ)] with t ht' htv
    have ht₀ : 0 < t := ht'
    have h := hl _ htv _ (mem_ball_self hκ)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht₀.le,dist_eq_norm] at h
    rw [norm_smul,norm_inv,Real.norm_of_nonneg ht₀.le,le_inv_mul_iff₀ ht₀]
    rwa [mul_left_comm]
  have hi : Function.Injective (fderiv ℝ f w) := by
    intro u v he
    have h := hd (u-v)
    rw [map_sub,he,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h hC) (norm_nonneg _)))
  have hinv : (fderiv ℝ f w).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ f w).toLinearMap hi).toContinuousLinearEquiv,rfl⟩
  refine ⟨hinv,ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hC.le) fun v => ?_⟩
  rw [le_inv_mul_iff₀ hC]
  simpa only [hinv.self_apply_inverse] using hd ((fderiv ℝ f w).inverse v)

local notation "I" => 𝓘(ℝ, X)

theorem invertible_in_chart {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    {χ : OpenPartialHomeomorph N X} (hχ : χ ∈ maximalAtlas I ∞ N)
    (hw : w ∈ χ.target) {F : N → X}
    (hi : (fderiv ℝ (F ∘ χ.symm) w).IsInvertible) :
    (mfderiv I I F (χ.symm w)).IsInvertible := by
  obtain ⟨q,hq,rfl⟩ := χ.surjOn hw
  rw [χ.left_inv hq]
  have he : (F ∘ χ.symm) ∘ χ =ᶠ[𝓝 q] F := by
    filter_upwards [χ.open_source.mem_nhds hq] with r hr
    simp only [Function.comp_apply,χ.left_inv hr]
  have hd := mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_of_isInvertible_fderiv hi)
  rw [← he.mfderiv_eq, mfderiv_comp _ hd
    ((contMDiffAt_of_mem_maximalAtlas hχ hq).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact hi.comp (show (mfderiv I I χ q).IsInvertible from ⟨Atlas.differential hχ hq,rfl⟩)

end LocalGluing
end Curvature.Harmonic
