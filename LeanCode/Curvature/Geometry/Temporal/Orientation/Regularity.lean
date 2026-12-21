import Curvature.Measure.Coarea.Temporal.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Continuity of the temporal normal and smooth local test fields

For `st:classical-assembly:setting`, the clock is only C¹. Its gradient
and normal have continuous ambient components in each extended chart.
The fields with constant chart components are smooth also at a face.
-/

open Filter Set Manifold IsManifold Bundle VectorField
open scoped Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea.TemporalSlab

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M]

theorem constant_field_smooth [FiniteDimensional ℝ E] (a : M) (v : E) :
    ContMDiffOn I I.tangent ∞
      (fun z => TotalSpace.mk' E z ((chartD I a z).inverse v)) (extChartAt I a).source := by
  letI := FiniteDimensional.complete ℝ E
  intro z hz
  have hc : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I a) z :=
    contMDiffOn_extChartAt.contMDiffAt
      ((chartAt H a).open_source.mem_nhds (by rwa [← extChartAt_source I]))
  have hv : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E).tangent ∞
      (fun y => (⟨y,v⟩ : TangentBundle 𝓘(ℝ,E) E)) (extChartAt I a z) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact (hv.mpullback_vectorField_preimage hc (chartD_invertible I hz)
    (by simp)).contMDiffWithinAt

variable [FiniteDimensional ℝ E] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)

include h

theorem clock_deriv_continuous (a : M) :
    ContinuousOn (fun p =>
      fderivWithin ℝ (t ∘ (extChartAt I a).symm) (extChartAt I a).target (extChartAt I a p))
      (extChartAt I a).source := by
  have hc : ContDiffOn ℝ 1 (t ∘ (extChartAt I a).symm) (extChartAt I a).target :=
    contMDiffOn_iff_contDiffOn.mp (h.clock.comp_contMDiffOn (contMDiffOn_extChartAt_symm _))
  exact (hc.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target _) le_rfl).comp
    (continuousOn_extChartAt _) (extChartAt I a).mapsTo

theorem gradient_continuous (a : M) :
    ContinuousOn (fun p => chartD I a p (gradient I g t p)) (extChartAt I a).source := by
  letI := FiniteDimensional.complete ℝ E
  let X := extChartAt I a
  let D := fderivWithin ℝ (t ∘ X.symm) X.target
  intro p hp
  obtain ⟨G,U,A⟩ := h.metric.toSmoothMetric.local_extension p a hp
  have hi := A.metric.smooth_inverse.continuousOn.continuousAt (A.metric.isOpen.mem_nhds A.mem)
  have hc := (hi.comp (continuousAt_extChartAt' hp)).clm_apply
    ((h.clock_deriv_continuous a).continuousAt (extChartAt_source_mem_nhds' hp))
  apply ContinuousAt.continuousWithinAt
  apply hc.congr
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)]
    with z hz hU
  have he : mvfderiv I t z = (D (X z)).comp (chartD I a z) := by
    ext u
    exact (Current.scalar_entry_deriv_at (h.clock.mdifferentiable one_ne_zero z) hz u).symm
  symm
  change chartD I a z (gradient I g t z) = (G (X z)).inverse (D (X z))
  rw [gradient, he]
  exact h.metric.toSmoothMetric.inverse_map
    (show MetricRepresentative I g a z G U from ⟨hz,hU,A.metric,A.agrees⟩) _

theorem normal_continuous (a : M) :
    ContinuousOn (fun p => chartD I a p (normal I g t p)) (extChartAt I a).source := by
  simp only [normal,map_smul]
  exact h.lapse_continuous.neg.continuousOn.smul (h.gradient_continuous a)

theorem constant_field_dt (a : M) (v : E) :
    ContinuousOn (fun p => mvfderiv I t p ((chartD I a p).inverse v))
      (extChartAt I a).source := by
  apply ((h.clock_deriv_continuous a).clm_apply (continuousOn_const (c := v))).congr
  intro z hz
  change mvfderiv I t z ((chartD I a z).inverse v) = _
  rw [← Current.scalar_entry_deriv_at (h.clock.mdifferentiable one_ne_zero z) hz,
    (chartD_invertible I hz).self_apply_inverse]

theorem constant_field_square (a : M) (v : E) :
    ContinuousOn (fun p => g p ((chartD I a p).inverse v) ((chartD I a p).inverse v))
      (extChartAt I a).source := by
  intro p hp
  obtain ⟨G,U,A⟩ := h.metric.toSmoothMetric.local_extension p a hp
  have hc := A.metric.smooth.continuousOn.continuousAt (A.metric.isOpen.mem_nhds A.mem)
  have hv := (hc.comp (continuousAt_extChartAt' hp)).clm_apply (continuousAt_const (y := v))
  apply ContinuousAt.continuousWithinAt
  apply (hv.clm_apply (continuousAt_const (y := v))).congr
  filter_upwards [extChartAt_source_mem_nhds' hp,
    (continuousAt_extChartAt' hp).preimage_mem_nhds (A.metric.isOpen.mem_nhds A.mem)]
    with z hz hU
  change G (extChartAt I a z) v v = _
  rw [A.agrees ⟨(extChartAt I a).map_source hz,hU⟩,chartMetric_apply,
    (extChartAt I a).left_inv hz]

end Curvature.Coarea.TemporalSlab
