import Curvature.Heat.Plane.Metric
import Curvature.Sobolev.Cutoff
import Curvature.Analysis.DominatedNorm

/-!
# Exhaustion by compactly supported multipliers

For `st:heat-a:form-domain`(5) the dilations have uniformly bounded
first derivatives. On every fixed ball all sufficiently late multipliers
are identically one. This reduces both L² limits to the tail estimate.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Heat.Plane.Exhaustion

open Sobolev (cutoff cutoff_smooth cutoff_compact cutoff_zero cutoff_scaled_one axis norm_axis)

def radius (n : ℕ) : ℝ := n + (1 : ℝ)

theorem one_le (n : ℕ) : 1 ≤ radius n := by simp [radius]

theorem pos (n : ℕ) : 0 < radius n := zero_lt_one.trans_le (one_le n)

def χ (n : ℕ) (x : X) := cutoff ((radius n)⁻¹ • x)

theorem smooth (n : ℕ) : ContDiff ℝ ∞ (χ n) :=
  cutoff_smooth.comp (f := fun x => (radius n)⁻¹ • x) (by fun_prop)

theorem compact (n : ℕ) : HasCompactSupport (χ n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (2 * radius n)) (Function.support_subset_iff'.mpr ?_)
  intro x hx
  apply cutoff_zero
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos n).le),le_inv_mul_iff₀ (pos n),mul_comm]
  exact le_of_not_ge (by simpa [mem_closedBall] using hx)

theorem bound (n : ℕ) (x : X) : ‖χ n x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ χ n x from Sobolev.cutoff_nonneg _)]
  exact Sobolev.cutoff_le_one _

theorem plateau {n : ℕ} {x : X} (hx : ‖x‖ < radius n) :
    χ n x = 1 ∧ fderiv ℝ (χ n) x = 0 := by
  have he : χ n =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono
      fun _ hy => cutoff_scaled_one (pos n) (le_of_lt hy)
  exact ⟨he.eq_of_nhds,he.fderiv_eq.trans (fderiv_const_apply _)⟩

theorem derivative_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ n x (i : Fin 2),
    ‖fderiv ℝ (χ n) x (axis i)‖ ≤ M := by
  have hk : HasCompactSupport (fderiv ℝ (cutoff : X → ℝ)) := cutoff_compact.fderiv ℝ
  obtain ⟨C,hb⟩ := hk.exists_bound_of_continuous (cutoff_smooth.continuous_fderiv (by simp))
  refine ⟨C,(norm_nonneg _).trans (hb 0),fun n x i => ?_⟩
  have hd : fderiv ℝ (χ n) x = (fderiv ℝ cutoff ((radius n)⁻¹ • x)).comp
      ((radius n)⁻¹ • ContinuousLinearMap.id ℝ X) :=
    ((cutoff_smooth.differentiable (by simp) _).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (radius n)⁻¹)).fderiv
  rw [hd,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply]
  refine ((fderiv ℝ cutoff _).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos n).le),norm_axis,mul_one]
  exact (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le n))).trans (hb _)

theorem tendsto_of_tail {E : Type*} [NormedAddCommGroup E] {μ : Measure X}
    (v : ℕ → Lp E 2 μ) (u : Lp E 2 μ) {g : X → ℝ} (hg : MemLp g 2 μ)
    (h : ∀ n, ∀ᵐ x ∂μ, ‖v n x - u x‖ ≤ g x ∧ (‖x‖ < radius n → v n x = u x)) :
    Tendsto v atTop (𝓝 u) := by
  let A (n) := {x : X | radius n ≤ ‖x‖}
  have hm (n) : MeasurableSet (A n) := measurableSet_le measurable_const measurable_norm
  have hr : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ A n :=
    .of_forall fun x => (hr.eventually (eventually_gt_atTop ‖x‖)).mono fun _ hn => hn.not_ge
  have hu := (DominatedNorm.tails (by norm_num) (by norm_num) hg hm ht).2.1
  refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' v u).mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le) ?_)
  intro n
  apply eLpNorm_mono_ae
  filter_upwards [h n] with x hx
  rw [Pi.sub_apply]
  by_cases ha : x ∈ A n
  · rw [indicator_of_mem ha,Real.norm_eq_abs]
    exact hx.1.trans (le_abs_self _)
  · rw [hx.2 (lt_of_not_ge ha),sub_self,norm_zero]
    exact norm_nonneg _

end Curvature.Heat.Plane.Exhaustion
