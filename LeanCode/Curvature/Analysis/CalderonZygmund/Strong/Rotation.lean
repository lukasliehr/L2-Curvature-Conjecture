import Curvature.Analysis.CalderonZygmund.Setting.Symbols
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Rotation formula on the unit ball

For `sc:cz:Lp`, use one reflection carrying the first coordinate
axis to a prescribed direction and another in the line of that
direction. The second reflection cancels all transverse entries
simultaneously. It also gives cancellation at zero.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Real RealInnerProductSpace
noncomputable section

namespace Curvature.Elliptic.CZ.Rotation

open Sobolev (axis)

abbrev B : Set X := ball 0 1
abbrev μ : Measure X := volume.restrict B

instance finite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

theorem integral_isometry {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : X ≃ₗᵢ[ℝ] X) (f : X → V) :
    (∫ v, f (U v) ∂μ) = ∫ v, f v ∂μ := by
  rw [μ,← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
    ← MeasureTheory.integral_comp U (B.indicator f)]
  exact integral_congr_ae (.of_forall fun v => by simp [Set.indicator,B])

def mass : ℝ := ∫ v, |v 0| ∂μ

theorem coordinate_mem (j : Fin 3) : Integrable (fun v => |v j|) μ :=
  (integrable_const (1:ℝ)).mono' (by fun_prop)
    ((ae_restrict_mem measurableSet_ball).mono fun v hv => by
      simpa using (PiLp.norm_apply_le v j).trans (mem_ball_zero_iff.mp hv).le)

theorem mass_pos : 0 < mass := by
  let f (v : X) := |v 0|
  refine (setIntegral_pos_iff_support_of_nonneg_ae (μ := volume) (s := B) (f := f)
    (.of_forall fun _ => abs_nonneg _) (coordinate_mem 0)).mpr ?_
  have hc : Continuous f := (EuclideanSpace.proj _).continuous.abs
  apply (hc.isOpen_support.inter isOpen_ball).measure_pos volume
  refine ⟨(1/2:ℝ) • axis 0,?_,?_⟩
  · simp [Function.mem_support,f,axis]
  · rw [mem_ball_zero_iff,norm_smul,Sobolev.norm_axis]
    norm_num

theorem moment (ξ : X) : (∫ v, |⟪v,ξ⟫| ∂μ) = ‖ξ‖ * mass := by
  let a : X := ‖ξ‖ • axis 0
  let U := (ℝ ∙ (a - ξ))ᗮ.reflection
  have hu : U a = ξ := Submodule.reflection_sub (by
    simp [a,norm_smul])
  rw [← integral_isometry U (fun v => |⟪v,ξ⟫|),mass,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only
  rw [← show ⟪U v,U a⟫ = ⟪U v,ξ⟫ by rw [hu],U.inner_map_map]
  simp [a,axis,real_inner_smul_right,abs_mul,EuclideanSpace.inner_single_right]

theorem coordinate_mass (j : Fin 3) : (∫ v, |v j| ∂μ) = mass := by
  have h := moment (axis j)
  rw [Sobolev.norm_axis,one_mul] at h
  simpa only [axis,EuclideanSpace.inner_single_right,one_mul,RCLike.conj_to_real] using h

private theorem average (ξ v : X) (j : Fin 3) :
    let U := (ℝ ∙ ξ).reflection
    let s (y : X) := if ⟪y,ξ⟫ < 0 then (-1:ℝ) else 1
    v j * s v + (U v) j * s (U v) = 2 * (ξ j / ‖ξ‖^2) * |⟪v,ξ⟫| := by
  intro U s
  have hf : U ξ = ξ := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_span_singleton_self ξ)
  have he := U.inner_map_map v ξ
  rw [hf] at he
  have hs : s (U v) = s v := by unfold s; rw [he]
  rw [hs,← add_mul]
  unfold U
  rw [Submodule.reflection_singleton_apply,two_smul]
  simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,real_inner_comm v ξ,RCLike.ofReal_real_eq_id,id_eq]
  unfold s
  split
  next h => rw [abs_of_neg h]; ring
  next h => rw [abs_of_nonneg (not_lt.mp h)]; ring

theorem formula (j : Fin 3) (ξ : X) :
    (∫ v, v j * (if ⟪v,ξ⟫ < 0 then (-1:ℝ) else 1) ∂μ) = mass * (ξ j / ‖ξ‖) := by
  let U := (ℝ ∙ ξ).reflection
  let f (v : X) := v j * (if ⟪v,ξ⟫ < 0 then (-1:ℝ) else 1)
  have hm : Measurable f := (EuclideanSpace.proj j).continuous.measurable.mul
    (Measurable.ite (measurableSet_lt (continuous_id.inner continuous_const).measurable
      measurable_const) measurable_const measurable_const)
  have hi : Integrable f μ := (coordinate_mem j).mono' hm.aestronglyMeasurable
    (.of_forall fun v => by simp only [f]; split <;> simp)
  have hv : Integrable (fun v => f (U v)) μ := by
    refine (integrable_const (1:ℝ)).mono' (hm.comp U.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
    have hh := (PiLp.norm_apply_le (U v) j).trans
      ((U.norm_map _).trans_le (mem_ball_zero_iff.mp hv).le)
    unfold f
    split <;> simpa using hh
  have hh : (∫ v, f v ∂μ) + (∫ v, f v ∂μ) = 2 * (ξ j / ‖ξ‖^2) * (‖ξ‖ * mass) := by
    nth_rw 2 [← integral_isometry U f]
    rw [← integral_add hi hv,← moment,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun v => average ξ v j)
  change (∫ v, f v ∂μ) = _
  rw [← two_mul] at hh
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [hh]
  by_cases h : ξ = 0
  · simp [h]
  · have hn := norm_ne_zero_iff.mpr h
    field_simp

end Curvature.Elliptic.CZ.Rotation
