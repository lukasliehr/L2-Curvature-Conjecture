import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Weighted chart measures

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`) and Part 6, Proposition 30.9
(`sc:coarea:volume`). The parametrization goes from Euclidean coordinates
to the manifold. Its local measure only uses the restriction of the map
and of the weight to the actual parameter set, including at a face.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature

/-- Coordinate data needed to assign a measure to a chart. The parameter
set can be relatively open in a coordinate half-space. -/
structure DensityChart (E M : Type*) [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace M] extends PartialEquiv E M where
  source_measurable : MeasurableSet source
  target_open : IsOpen target
  parametrization_cont : ContinuousOn toFun source
  coordinates_cont : ContinuousOn invFun target
  weight : E → ℝ
  weight_cont : ContinuousOn weight source
  weight_pos : ∀ y ∈ source, 0 < weight y

namespace DensityChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (X : DensityChart E M)

/-- Parameter set for a patch. The intersection excludes all values off the chart. -/
def patch (A : Set M) : Set E := X.source ∩ X.toFun ⁻¹' A

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem patch_measurable {A : Set M} (hA : MeasurableSet A) : MeasurableSet (X.patch A) := by
  have h := MeasurableSet.subtype_image X.source_measurable
    ((continuousOn_iff_continuous_restrict.mp X.parametrization_cont).measurable hA)
  unfold patch
  rw [← Subtype.image_preimage_coe]
  exact h

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
theorem patch_eq_image {A : Set M} (hs : A ⊆ X.target) : X.patch A = X.invFun '' A :=
  (X.toPartialEquiv.symm.image_eq_target_inter_inv_preimage hs).symm

/-- The locally prescribed Borel measure, pushed forward from the subtype
of valid coordinates. -/
def localMeasure : Measure M :=
  ((volume.comap (Subtype.val : X.source → E)).withDensity
    (fun y ↦ ENNReal.ofReal (X.weight y))).map (X.source.restrict X.toFun)

theorem localMeasure_apply {A : Set M} (hA : MeasurableSet A) :
    X.localMeasure A = ∫⁻ y in X.patch A, ENNReal.ofReal (X.weight y) := by
  have h := (continuousOn_iff_continuous_restrict.mp X.parametrization_cont).measurable
  rw [localMeasure, Measure.map_apply h hA, withDensity_apply _ (h hA),
    setLIntegral_subtype X.source_measurable _ (fun y ↦ ENNReal.ofReal (X.weight y))]
  rw [show Subtype.val '' (X.source.restrict X.toFun ⁻¹' A) = X.patch A from
    Subtype.image_preimage_coe X.source (X.toFun ⁻¹' A)]

theorem restrict_localMeasure : X.localMeasure.restrict X.target = X.localMeasure := by
  ext A hA
  rw [Measure.restrict_apply hA, X.localMeasure_apply (hA.inter X.target_open.measurableSet),
    X.localMeasure_apply hA]
  have he : X.patch (A ∩ X.target) = X.patch A := by
    exact Set.ext fun y ↦ ⟨fun h ↦ ⟨h.1, h.2.1⟩,
      fun h ↦ ⟨h.1, h.2, X.toPartialEquiv.map_source h.1⟩⟩
  rw [he]

/-- Pull integration of a Borel function back to the full parameter set. -/
theorem lintegral_localMeasure {f : M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂X.localMeasure) =
      ∫⁻ y in X.source, f (X.toFun y) * ENNReal.ofReal (X.weight y) := by
  have h := (continuousOn_iff_continuous_restrict.mp X.parametrization_cont).measurable
  have hw := (continuousOn_iff_continuous_restrict.mp X.weight_cont).measurable.ennreal_ofReal
  erw [localMeasure, lintegral_map hf h, lintegral_withDensity_eq_lintegral_mul _ hw (hf.comp h),
    ← lintegral_subtype_comap X.source_measurable]
  exact lintegral_congr fun _ ↦ mul_comm _ _

/-- A compactness argument is local. Continuity bounds the weight near
the coordinate point, and the coordinate ball has finite volume. -/
theorem finite_neighborhood {p : M} (hp : p ∈ X.target) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ V ⊆ X.target ∧ X.localMeasure V < ∞ := by
  let y := X.invFun p
  let C := X.weight y + 1
  let V := X.target ∩ X.invFun ⁻¹' ball y 1 ∩ (X.weight ∘ X.invFun) ⁻¹' Iio C
  have hcont : ContinuousOn (X.weight ∘ X.invFun) X.target :=
    X.weight_cont.comp X.coordinates_cont (fun _ hx ↦ X.toPartialEquiv.map_target hx)
  have hopen : IsOpen V := (hcont.mono inter_subset_left).isOpen_inter_preimage
    (X.coordinates_cont.isOpen_inter_preimage X.target_open isOpen_ball) isOpen_Iio
  have hv : p ∈ V := ⟨⟨hp, mem_ball_self zero_lt_one⟩, show X.weight y < C from lt_add_one _⟩
  refine ⟨V, hopen.mem_nhds hv, hopen, fun _ h ↦ h.1.1, ?_⟩
  have hsub : X.patch V ⊆ ball y 1 := by
    intro z hz
    have h : X.invFun (X.toFun z) ∈ ball y 1 := hz.2.1.2
    rwa [show X.invFun (X.toFun z) = z from X.left_inv' hz.1] at h
  have hbound (z) (hz : z ∈ X.patch V) : X.weight z < C := by
    have h : X.weight (X.invFun (X.toFun z)) < C := hz.2.2
    rwa [show X.invFun (X.toFun z) = z from X.left_inv' hz.1] at h
  rw [X.localMeasure_apply hopen.measurableSet]
  calc
    _ ≤ ∫⁻ _ in X.patch V, ENNReal.ofReal C :=
      setLIntegral_mono measurable_const fun z hz ↦ ENNReal.ofReal_le_ofReal (hbound z hz).le
    _ = _ := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono hsub).trans_lt measure_ball_lt_top)

end DensityChart
end Curvature
