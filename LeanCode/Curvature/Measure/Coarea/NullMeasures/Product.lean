import Curvature.Measure.Coarea.NullMeasures.Complex
import Curvature.Measure.Coarea.NullMeasures.Compact

/-!
# Disintegration on the original zero-shift product

The change to the Hilbert chart model in st:coarea:null-setting
preserves the section metric, both measures and the optical lapse.
The empty time case of sc:coarea:null-measures is handled separately
since it does not determine a proper time domain.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting


namespace ZeroShift
open NormalFoliation TopologicalSpace

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {u : I × M → ℝ}
    {hi : (I : Set ℝ).Nonempty} (h : Setting a hi u)

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "B" => ModelWithCorners.transContinuousLinearEquiv A (ContinuousLinearEquiv.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E))
local notation "S" => 𝓘(ℝ,E)
local notation "D" => 𝓘(ℝ,Plane)

theorem section_metric_compat (r : domain a hi) (s : ℝ) :
    letI := (h.embedded r s).charted
    inducedField D B ((hilbert_setting h).sectionInclusion r s) (hilbertMetric a) =
      inducedField D A (h.sectionInclusion r s) a.metric := by
  letI := (h.embedded r s).charted
  rw [(hilbert_setting h).section_metric_eq, h.section_metric_eq,hilbert_leaf_metric,
    a.leaf_metric]

private theorem same_volume {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N]
    [IsManifold D ∞ N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    {f g : BilinearField D N} (hf : SmoothMetric D f) (hg : SmoothMetric D g) (he : f = g) :
    hf.volumeMeasure planeBasis = hg.volumeMeasure planeBasis := by
  subst g
  rfl

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

theorem area_compat (r : domain a hi) (s : ℝ) :
    (hilbert_setting h).area r s = h.area r s := by
  letI := (h.embedded r s).charted
  letI := (h.embedded r s).manifold
  exact same_volume ((hilbert_setting h).section_metric r s).toSmoothMetric
    (h.section_metric r s).toSmoothMetric (section_metric_compat h r s)

theorem sectionMeasure_compat (r s : ℝ) :
    (hilbert_setting h).sectionMeasure r s = h.sectionMeasure r s := by
  by_cases hr : r ∈ (domain a hi).carrier
  · rw [(hilbert_setting h).sectionMeasure_eq ⟨r,hr⟩,h.sectionMeasure_eq ⟨r,hr⟩,area_compat]
    rfl
  · rw [(hilbert_setting h).section_outside hr,h.section_outside hr]

theorem nuT_compat : (hilbert_setting h).nuT = h.nuT := by
  funext s
  suffices he : (hilbert_setting h).sheetSection s = h.sheetSection s by
    rw [nuT,nuT,he]
  funext r
  by_cases hr : r ∈ (domain a hi).carrier
  · rw [(hilbert_setting h).sheetSection_eq s ⟨r,hr⟩,h.sheetSection_eq s ⟨r,hr⟩,area_compat]
    rfl
  · rw [(hilbert_setting h).sheetSection_outside s hr,h.sheetSection_outside s hr]

theorem nuL_compat : (hilbert_setting h).nuL = h.nuL := by
  funext s
  rw [nuL,nuL,nuT_compat]
  have he : (hilbert_setting h).n = h.n :=
    funext fun p => (hilbert_lapse a p).trans (lapse_eq a p).symm
  rw [he]

variable [MeasurableSpace E] [BorelSpace E]

theorem optical_disintegration :
    SheetDisintegration (dV a) h.nuL h.b ∧
    SheetDisintegration (dV a) h.nuT (fun p => a.lapseValue p * h.b p) := by
  let c := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  have hl := (hilbert_setting h).volume_disintegration c
  have ht := (hilbert_setting h).volume_disintegration_time c
  have hn : (hilbert_setting h).n = a.lapseValue := funext (hilbert_lapse a)
  have he : (hilbert_setting h).b = h.b := funext (hilbert_b h)
  rw [nuL_compat h,he] at hl
  rw [nuT_compat h,he,hn] at ht
  rw [dV_eq a hi h.spatial]
  exact ⟨hl,ht⟩

theorem empty_product (a : Data (E := E) I M) (hi : (I : Set ℝ) = ∅)
    (u : I × M → ℝ) (ν : ∀ s, Measure (Sheet u s)) (w : I × M → ℝ) :
    dV a = 0 ∧ (∀ s, ν s = 0) ∧ SheetDisintegration (dV a) ν w := by
  letI : IsEmpty I := ⟨fun p => by
    have hp : p.val ∈ (I : Set ℝ) := p.property
    rw [hi] at hp
    exact hp⟩
  have hn (s : ℝ) : ν s = 0 := Subsingleton.elim _ _
  refine ⟨dV_empty a hi,hn,?_,fun p => isEmptyElim p,?_,?_⟩
  · intro C _
    rw [Set.eq_empty_of_isEmpty (w ⁻¹' C)]
    exact MeasurableSet.empty
  · intro f _
    simp only [hn,lintegral_zero_measure]
    exact measurable_const
  · intro f _
    simp only [dV_empty a hi,hn,lintegral_zero_measure,lintegral_zero]

end ZeroShift
end Curvature.Coarea
