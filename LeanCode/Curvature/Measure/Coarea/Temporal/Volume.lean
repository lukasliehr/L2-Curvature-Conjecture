import Curvature.Measure.Coarea.Temporal.Basic
import Curvature.Measure.ChartDensity.Euclidean
import Curvature.Measure.ChartDensity.Integration

/-!
# Spacetime volume and the measure of a single temporal level

`st:coarea:temporal-slab`. The open interior receives the metric
volume. On an included face the ambient volume is zero. Slice
integrals on any included level use its own induced metric.
-/

open Filter MeasureTheory Set Module Manifold
open scoped ENNReal Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea.TemporalSlab

variable {E V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Ambient

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (a : OrthonormalBasis ι ℝ E)

def dV : Measure M :=
  (h.metric.toSmoothMetric.volumeMeasure a).restrict (I.interior M)

theorem dV_apply {A : Set M} (hA : MeasurableSet A) :
    h.dV a A = h.metric.toSmoothMetric.volumeMeasure a (A ∩ I.interior M) :=
  Measure.restrict_apply hA

theorem dV_eq (hI : volume (frontier (range I)) = 0) :
    h.dV a = h.metric.toSmoothMetric.volumeMeasure a := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change h.metric.toSmoothMetric.volumeMeasure a (I.interior M)ᶜ = 0
  rw [ModelWithCorners.compl_interior]
  exact h.metric.toSmoothMetric.volumeMeasure_boundary a hI

theorem dV_boundary : h.dV a (I.boundary M) = 0 := by
  have hm := (ModelWithCorners.isOpen_interior (I := I) (M := M) one_ne_zero).measurableSet
  rw [← ModelWithCorners.compl_interior,h.dV_apply a hm.compl,compl_inter_self,measure_empty]

theorem dV_properties : IsLocallyFiniteMeasure (h.dV a) ∧
    (∀ K, IsCompact K → h.dV a K < ⊤) ∧ SigmaFinite (h.dV a) := by
  obtain ⟨hl,hk,hs⟩ := h.metric.toSmoothMetric.volumeMeasure_properties a
  unfold dV
  exact ⟨inferInstance,fun K hK => lt_of_le_of_lt (Measure.restrict_le_self _) (hk K hK),
    inferInstance⟩

end Ambient

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] [∀ r, MeasurableSpace (P r)] [∀ r, BorelSpace (P r)]
    [∀ r, SecondCountableTopology (P r)] (b : OrthonormalBasis κ ℝ V)

def sliceVolume (r : J) : Measure (P r) :=
  (h.slice_metric r).toSmoothMetric.volumeMeasure b

theorem sliceVolume_empty (r : J) [IsEmpty (P r)] : h.sliceVolume b r = 0 := by
  ext A _
  rw [Set.eq_empty_of_isEmpty A,measure_empty,measure_empty]

theorem sliceVolume_properties (r : J) : IsLocallyFiniteMeasure (h.sliceVolume b r) ∧
    (∀ K, IsCompact K → h.sliceVolume b r K < ⊤) ∧ SigmaFinite (h.sliceVolume b r) :=
  (h.slice_metric r).toSmoothMetric.volumeMeasure_properties b

variable [MeasurableSpace M]

open Classical in
/-- Slice volume pushed into the ambient manifold, zero outside the interval. -/
def slice (r : ℝ) : Measure M :=
  if hr : r ∈ J.carrier then (h.sliceVolume b ⟨r,hr⟩).map (j ⟨r,hr⟩) else 0

theorem slice_outside {r : ℝ} (hr : r ∉ J.carrier) : h.slice b r = 0 := by
  rw [slice,dif_neg hr]

theorem slice_eq (r : J) : h.slice b r = (h.sliceVolume b r).map (j r) := by
  rw [slice,dif_pos r.property]

variable [BorelSpace M]

theorem slice_apply (r : J) {A : Set M} (hA : MeasurableSet A) :
    h.slice b r A = h.sliceVolume b r (j r ⁻¹' A) := by
  rw [h.slice_eq b r,Measure.map_apply (h.embedding r).continuous.measurable hA]

theorem lintegral_slice (r : J) {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂h.slice b r) = ∫⁻ x, f (j r x) ∂h.sliceVolume b r := by
  rw [h.slice_eq b r,lintegral_map hf (h.embedding r).continuous.measurable]

end Curvature.Coarea.TemporalSlab
