import Curvature.Weighted.Elliptic.Basic
import Curvature.Weighted.Multiplier
import Curvature.Weighted.Locality
import Curvature.Weighted.Products
import Curvature.Measure.Mollifier.Weak

/-!
# Weighted L⁶ on the far exterior

For Lemma 16.37 (`st:fd016-2:potential`), multiply the full array
on the exterior by the fixed radial cutoff at the given scale. The
extension has exactly the same weighted norm as the localized field
on the exterior, since there is a collar on which it is zero.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real

noncomputable section

namespace Curvature.Weighted.Elliptic

open Sobolev (axis)

theorem weighted_extend_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {Ω : Region} {F : Set X} {s : ℕ} {δ : ℝ} {f : X → E}
    (hf : MemWeighted Ω s δ f) (hF : IsClosed F) (hs : F ⊆ Ω)
    (hz : f =ᵐ[volume.restrict ((Ω : Set X) \ F)] 0) :
    MemWeighted ⊤ s δ ((Ω : Set X).indicator f) ∧
    weightedNorm ⊤ s δ ((Ω : Set X).indicator f) = weightedNorm Ω s δ f := by
  have he : weightedNorm ⊤ s δ ((Ω : Set X).indicator f) = weightedNorm Ω s δ f := by
    refine congrArg (· ^ (1/2:ℝ)) (Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) ?_)
    rw [vol_top,vol,← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet]
    apply eLpNorm_congr_ae
    filter_upwards [hf.1.derivative_extend_closed hF hs hz (mem_indices.mp a.property)] with x hx
    by_cases h : x ∈ Ω <;> simp [weightedPartial,hx,h]
  exact ⟨⟨hf.1.extend_closed hF hs hz,he.trans_lt hf.2⟩,he⟩

namespace Far

def cutoffAt (R : ℝ) (x : X) := χ (R⁻¹ • x)

theorem cutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (cutoffAt R) :=
  cutoff.1.comp (show ContDiff ℝ ∞ (fun x : X => R⁻¹ • x) by fun_prop)

variable {R : ℝ}

theorem cutoff_zero (hr : 1 ≤ R) {x : X} (hx : ‖x‖ ≤ 5/4*R) : cutoffAt R x = 0 := by
  have hp := zero_lt_one.trans_le hr
  apply cutoff.2.2.1
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_comm]
  exact hx

theorem cutoff_one (hr : 1 ≤ R) {x : X} (hx : 2*R ≤ ‖x‖) : cutoffAt R x = 1 := by
  have hp := zero_lt_one.trans_le hr
  apply cutoff.2.2.2
  rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hp,mul_comm]
  exact hx

theorem cutoff_derivative (hr : 1 ≤ R) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ Metric.closedBall (0:X) 2, ‖fderiv ℝ χ x‖ ≤ C) (x : X) (i : Fin 3) :
    weight x * ‖fderiv ℝ (cutoffAt R) x (axis i)‖ ≤ √5 * C := by
  have hp := zero_lt_one.trans_le hr
  by_cases hx : ‖x‖ ≤ 2*R
  · have hs : R⁻¹ • x ∈ Metric.closedBall (0:X) 2 := by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ hp,mul_comm]
      exact hx
    have hz : weight x * R⁻¹ ≤ √5 := by
      rw [← div_eq_mul_inv,div_le_iff₀ hp,weight,Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
      nlinarith [sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ 2*R) |>.mpr hx]
    have he := ((cutoff.1.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)).fderiv
    change fderiv ℝ (cutoffAt R) x = _ at he
    rw [he,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
      map_smul,norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc]
    have hh := (fderiv ℝ χ (R⁻¹ • x)).le_of_opNorm_le (hb _ hs) (axis i)
    simp only [Sobolev.axis,PiLp.norm_single,norm_one,mul_one] at hh
    exact mul_le_mul hz hh (norm_nonneg _) (by positivity)
  · have he : cutoffAt R =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds (not_le.mp hx))]
        with y hy using cutoff_one hr hy.le
    rw [he.fderiv_eq]
    simpa using (by positivity : 0 ≤ √5 * C)

theorem cutoff_size (hr : 1 ≤ R) : Multiplier.size (exterior R) 1 (cutoffAt R) < ⊤ := by
  obtain ⟨C,hb⟩ := (isCompact_closedBall (0:X) 2).exists_bound_of_continuousOn
    (cutoff.1.continuous_fderiv (by simp)).continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb _ (Metric.mem_closedBall_self (by norm_num)))
  apply finite_iSup
  rintro ⟨α,hα⟩
  have ha := mem_indices.mp hα
  change eLpNorm (Multiplier.coefficient (cutoffAt R) α) ⊤ _ < ⊤
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_lt_top_of_ae_bound (C := max 1 (√5*C)) (.of_forall fun x => ?_)
  clear hα
  induction α using Mixed.index_induction with
  | base =>
    simp only [Multiplier.coefficient,Mixed.derivs_zero,degree_zero,pow_zero,one_mul]
    exact (Real.norm_of_nonneg (cutoff.2.1 _).1).trans_le ((cutoff.2.1 _).2.trans (le_max_left _ _))
  | step α i _ =>
    rw [degree_step] at ha
    obtain rfl : α = 0 := degree_eq_zero.mp (by omega)
    rw [zero_add,Multiplier.coefficient,Mixed.derivs_axis,coordinateDirections_unit]
    simp only [degree_unit,pow_one,Sobolev.directional,norm_mul,Real.norm_of_nonneg (weight_pos x).le]
    exact (cutoff_derivative hr hc hb x i).trans (le_max_right _ _)

def cost (R : ℝ) := ENNReal.ofReal (4*√10) * Multiplier.size (exterior R) 1 (cutoffAt R)

theorem cost_finite (hr : 1 ≤ R) : cost R < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (cutoff_size hr)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E}

def extension (R : ℝ) (f : X → E) :=
  (exterior R : Set X).indicator fun x => cutoffAt R x • f x

theorem extend (hr : 1 ≤ R) (hf : MemWeighted (exterior R) 1 (-3/2) f) :
    MemWeighted ⊤ 1 (-3/2) (extension R f) ∧
      weightedNorm ⊤ 1 (-3/2) (extension R f) ≤ cost R * weightedNorm (exterior R) 1 (-3/2) f := by
  obtain ⟨hm,hb⟩ := Multiplier.weighted_multiplier hf (cutoff_smooth R).contDiffOn
    (by decide : 1 ≤ 2) (cutoff_size hr)
  let F := {x : X | 5/4*R ≤ ‖x‖}
  have hF : IsClosed F := isClosed_le continuous_const continuous_norm
  have hs : F ⊆ (exterior R : Set X) := fun x hx =>
    lt_of_lt_of_le (by linarith : R < 5/4*R) hx
  have hz : (fun x => cutoffAt R x • f x) =ᵐ[volume.restrict ((exterior R : Set X) \ F)] 0 := by
    filter_upwards [ae_restrict_mem ((exterior R).isOpen.measurableSet.diff hF.measurableSet)]
      with x hx
    rw [cutoff_zero hr (lt_of_not_ge hx.2).le,zero_smul,Pi.zero_apply]
  obtain ⟨h,he⟩ := weighted_extend_closed hm hF hs hz
  exact ⟨h,he.trans_le hb⟩

omit [FiniteDimensional ℝ E] in
theorem agrees (hr : 1 ≤ R) (f : X → E) {x : X} (hx : x ∈ exterior (2*R)) :
    extension R f x = f x := by
  change 2*R < ‖x‖ at hx
  have he : x ∈ (exterior R : Set X) := (by linarith : R < ‖x‖)
  rw [extension,indicator_of_mem he,cutoff_one hr hx.le,one_smul]

theorem six (hr : 1 ≤ R) (hf : MemWeighted (exterior R) 1 (-3/2) f) :
    eLpNorm (fun x => weight x * ‖f x‖) 6 (vol (exterior (2*R))) ≤
      sixConstant (-3/2) * (cost R * weightedNorm (exterior R) 1 (-3/2) f) := by
  obtain ⟨he,hb⟩ := extend hr hf
  refine le_trans ?_ (he.six.2.trans (he.firstA_bound.trans (mul_le_mul_right hb _)))
  refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := (exterior (2*R) : Set X))))
  refine eLpNorm_mono_ae ?_
  filter_upwards [ae_restrict_mem (exterior (2*R)).isOpen.measurableSet] with x hx
  rw [powWeight_norm,agrees hr f hx,Real.norm_of_nonneg
    (mul_nonneg (weight_pos _).le (norm_nonneg _))]
  norm_num [firstWeight]

end Far
end Curvature.Weighted.Elliptic
