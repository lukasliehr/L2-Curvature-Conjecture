import Curvature.Bel.Cuts.Data.Area
import Curvature.Bel.RegularZero

/-!
# Measures and derivatives of a finite closed cut

Definition 19.28 (`st:fd021-1:cut-data`). The Euclidean hypersurface
measure is weighted by the reciprocal length of the Euclidean gradient
on the zero level. Its image in the ambient chart permits integration
on the actual closed face, also when the face is empty.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Cuts

open Sobolev (Domain)

namespace Level

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] (L : Level n V)
local notation "S" => 𝓘(ℝ,Domain n)

theorem weighted_integral (C : MetricCoordinates S L.Z) {f : L.Z → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ p in C.target, f p ∂L.weighted) = ∫⁻ y in C.source,
      ENNReal.ofReal (L.factor (C.toFun y)) * f (C.toFun y) *
        ENNReal.ofReal (C.density (basis n) L.metric y) := by
  have hw := L.factor_continuous.measurable.ennreal_ofReal
  rw [weighted,restrict_withDensity C.target_open.measurableSet,
    lintegral_withDensity_eq_lintegral_mul _ hw hf,area,
    L.riemannian.toSmoothMetric.volumeMeasure_restrict (basis n) C]
  exact (C.weighted (basis n) L.riemannian.toSmoothMetric).lintegral_localMeasure (hw.mul hf)

theorem hasChartDensity {m : ℕ} (L : Level (m+1) V) :
    HasChartDensity 𝓘(ℝ,Domain (m+1)) L.weighted := by
  intro p
  let C := MetricCoordinates.preferred 𝓘(ℝ,Domain (m+1)) p
  refine ⟨fun y => ENNReal.ofReal (L.factor (C.toFun y)) *
    ENNReal.ofReal (C.density (basis (m+1)) L.metric y),fun A hA hs => ?_⟩
  have he := L.weighted_integral C ((measurable_const (a := (1:ℝ≥0∞))).indicator hA)
  have hsub : A ⊆ C.target := hs
  rw [lintegral_indicator hA,Measure.restrict_restrict_of_subset hsub,lintegral_one,Measure.restrict_apply_univ] at he
  let T := C.weighted (basis (m+1)) L.riemannian.toSmoothMetric
  rw [he,show extChartAt 𝓘(ℝ,Domain (m+1)) p '' A = T.patch A from (T.patch_eq_image hs).symm]
  have ht := T.patch_measurable hA
  have hi : T.patch A ⊆ C.source := inter_subset_left
  rw [← Measure.restrict_restrict_of_subset hi,← lintegral_indicator ht]
  apply setLIntegral_congr_fun C.source_measurable
  intro y hy
  dsimp only
  by_cases h : C.toFun y ∈ A
  · rw [indicator_of_mem h,indicator_of_mem (show y ∈ T.patch A from ⟨hy,h⟩)]
    simp
  · rw [indicator_of_notMem h,indicator_of_notMem
      (show y ∉ T.patch A from fun he => h he.2)]
    simp

end Level

namespace Data

variable {ι : Type*} [Fintype ι] (d : Data ι) (i : ι)

def σ : Measure ChartPoint := (d.level i).σ

theorem sigma_face : d.σ i (d.face i) < ⊤ :=
  (d.level i).sigma_finite (d.compact_face i) inter_subset_right

theorem integrable_face {f : ChartPoint → ℝ} (hf : ContinuousOn f (d.W i)) :
    IntegrableOn f (d.face i) (d.σ i) := by
  have hc := hf.mono (show d.face i ⊆ d.W i from inter_subset_right.trans (d.Z_sub i))
  obtain ⟨B,hB⟩ := (d.compact_face i).exists_bound_of_continuousOn hc
  exact IntegrableOn.of_bound (d.sigma_face i) (hc.aestronglyMeasurable
    (d.compact_face i).measurableSet) B
    ((ae_restrict_mem (d.compact_face i).measurableSet).mono hB)

theorem sigma_supported : ∀ᵐ x ∂d.σ i, x ∈ d.Z i :=
  ae_map_iff (measurable_subtype_coe.aemeasurable (μ := (d.level i).weighted))
    (d.measurable_Z i) |>.mpr (.of_forall fun x => x.property)

theorem sigma_null {A : Set ChartPoint} (hA : MeasurableSet A) :
    d.σ i A = 0 ↔
      (d.level i).weighted ((Subtype.val : (d.level i).Z → ChartPoint) ⁻¹' A) = 0 := by
  rw [σ,Level.σ,Measure.map_apply measurable_subtype_coe hA]

end Data

end Curvature.Bel.Cuts
