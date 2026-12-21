import Curvature.FIO.Homogeneous.Extension
import Curvature.Analysis.DominatedNorm

/-!
# Surjectivity by removal of low frequencies

A lower frequency cutoff makes division by the radius a bounded
operation. The outputs converge as the cutoff shrinks to the
null origin. The isometric image is closed by completeness.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff Distributions
noncomputable section

namespace Curvature.FIO.Homogeneous

open Sobolev (L2Class axis Hs HasWeakDeriv)
open Fourier.Normalization (exists_partial_iff)
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

theorem mem_range_of_radial {f y : Scalar}
    (hy : ⇑(frequency y) =ᵐ[volume] fun ξ => ‖ξ‖ • frequency f ξ) :
    y ∈ Set.range operator := by
  have hm (j : Fin 3) : ∃ v : X → ℂ, HasWeakDeriv volume ⊤ [axis j] f v ∧ MemLp v 2 := by
    have hc : MemLp (fun ξ => m j ξ * frequency y ξ) 2 := by
      refine (Lp.memLp (frequency y)).mono
        ((m_measurable j).aestronglyMeasurable.mul (Lp.memLp _).1) ?_
      filter_upwards with ξ
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (m_bound _ _)
    obtain ⟨v,hv⟩ := (exists_partial_iff j f).mpr (hc.ae_eq (by
      filter_upwards [hy] with ξ hξ
      rw [hξ,m_radius]))
    exact ⟨v,hv,Lp.memLp _⟩
  obtain ⟨_,_,_,_,_,v,hv,_⟩ := Sobolev.Homogeneous.h1_l6_of_partials ℂ (Lp.memLp f) hm
  exact ⟨v,(related v).unique (related_of_radius hv hy)⟩

private def outside (n : ℕ) := {ξ : X | ((n:ℝ)+1)⁻¹ ≤ ‖ξ‖}

private theorem measurable_outside (n : ℕ) : MeasurableSet (outside n) :=
  measurableSet_le measurable_const measurable_norm

private theorem eventually_outside {ξ : X} (hx : ξ ≠ 0) : ∀ᶠ n in atTop, ξ ∈ outside n := by
  have hp := norm_pos_iff.mpr hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖ξ‖⁻¹)] with n hn
  exact (inv_le_comm₀ (by positivity : 0 < (n:ℝ)+1) hp).mpr
    (hn.trans (le_add_of_nonneg_right zero_le_one))

private theorem solve_cut (y : Scalar) (n : ℕ) :
    frequency.symm (((Lp.memLp y).indicator (measurable_outside n)).toLp _) ∈
      Set.range operator := by
  let v := (outside n).indicator (y : X → ℂ)
  have hv : MemLp v 2 := (Lp.memLp y).indicator (measurable_outside n)
  have hm : MemLp (fun ξ => ‖ξ‖⁻¹ • v ξ) 2 := by
    refine hv.of_le_mul (c := (n:ℝ)+1)
      (measurable_norm.inv.aestronglyMeasurable.smul hv.1) ?_
    filter_upwards with ξ
    by_cases h : ξ ∈ outside n
    · have hp := lt_of_lt_of_le (by positivity : 0 < ((n:ℝ)+1)⁻¹) h
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hp (by positivity)).mpr h) (norm_nonneg _)
    · simp [v,indicator_of_notMem h]
  refine mem_range_of_radial (f := frequency.symm (hm.toLp _)) ?_
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  refine hv.coeFn_toLp.trans ?_
  filter_upwards [hm.coeFn_toLp,Measure.ae_ne volume (0:X)] with ξ he hx
  rw [he,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

private theorem cut_tendsto (y : Scalar) :
    Tendsto (fun n => ((Lp.memLp y).indicator (measurable_outside n)).toLp _) atTop (𝓝 y) := by
  have hm : ∀ᵐ ξ ∂(volume : Measure X), ∀ᶠ n in atTop, ξ ∉ (outside n)ᶜ :=
    (Measure.ae_ne volume (0:X)).mono fun _ hx =>
      (eventually_outside hx).mono fun _ h => fun h' => h' h
  have ht := (DominatedNorm.tails (l := atTop) (by norm_num) (by simp) (Lp.memLp y)
    (fun n => (measurable_outside n).compl) hm).2.1
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  refine ht.congr' (.of_forall fun n => ?_)
  rw [← eLpNorm_neg ((outside n)ᶜ.indicator (y : X → ℂ))]
  apply eLpNorm_congr_ae
  filter_upwards [((Lp.memLp y).indicator (measurable_outside n)).coeFn_toLp] with ξ h
  by_cases hx : ξ ∈ outside n <;> simp [h,hx]

theorem surjective : Function.Surjective operator := by
  intro y
  have he := (frequency.symm.continuous.tendsto _).comp (cut_tendsto (frequency y))
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  exact operator.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto he
    (.of_forall fun n => solve_cut (frequency y) n)

def absolute : Dot ≃ₗᵢ[ℂ] Scalar := LinearIsometryEquiv.ofSurjective operator surjective

theorem absolute_H1 (v : First) :
    ⇑(frequency (absolute (includeH1 v))) =ᵐ[volume]
      fun ξ => ‖ξ‖ • frequency (Hs.physical zero_le_one v) ξ :=
  formula (includeH1_value v)

theorem preimage (y : Scalar) : ∃! v : Dot, absolute v = y ∧ ‖v.gradient‖ = ‖y‖ := by
  refine ⟨absolute.symm y,⟨absolute.apply_symm_apply _,?_⟩,fun v h => absolute.injective ?_⟩
  · rw [Sobolev.Homogeneous.DotH1.norm_gradient,LinearIsometryEquiv.norm_map]
  · rw [h.1,LinearIsometryEquiv.apply_symm_apply]

theorem component_identity (j : Fin 3) (v : Dot) :
    ⇑(frequency (component j v)) =ᵐ[volume] fun ξ => m j ξ * frequency (absolute v) ξ :=
  related v j

end Curvature.FIO.Homogeneous
