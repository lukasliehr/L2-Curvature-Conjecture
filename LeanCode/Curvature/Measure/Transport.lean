import Curvature.Measure.Completion
import Curvature.Measure.ChartDensity
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Transport of integral norms and Riemannian volume

Part 19, `st:fm190-1:measure-transport`. A measurable equivalence
transports restrictions, completions, arbitrary extended norms and
Banach integrals. For a metric-preserving diffeomorphism use the
same Euclidean parameters on the two manifolds, including on faces
and in dimension zero.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Manifold

noncomputable section

namespace Curvature.Transport

section Measures
open scoped ENNReal

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {e : X ≃ᵐ Y} (h : MeasurePreserving e μ ν)

include h in
theorem restrictions (s : Set Y) :
    μ (e ⁻¹' s) = ν s ∧ (μ.restrict (e ⁻¹' s)).map e = ν.restrict s ∧
      MeasurePreserving e.symm ν μ :=
  ⟨h.measure_preimage_emb e.measurableEmbedding s,
    (h.restrict_preimage_emb e.measurableEmbedding s).map_eq, h.symm e⟩

/-- The same bijection in both completed measurable spaces. -/
def completed : NullMeasurableSpace X μ ≃ᵐ NullMeasurableSpace Y ν where
  toEquiv := e.toEquiv
  measurable_toFun := (measurePreserving_completion h).measurable
  measurable_invFun := (measurePreserving_completion (h.symm e)).measurable

theorem completed_preserving :
    MeasurePreserving (α := NullMeasurableSpace X μ) (β := NullMeasurableSpace Y ν)
      (completed h) μ.completion ν.completion :=
  let hc := measurePreserving_completion h
  hc

include h in
theorem norm [NormedAddCommGroup E] (p : ℝ≥0∞) (u : Y → E) :
    eLpNorm (u ∘ e) p μ = eLpNorm u p ν := by
  rw [← h.map_eq, e.measurableEmbedding.eLpNorm_map_measure]

include h in
theorem integral [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Y → E} (hm : AEStronglyMeasurable u ν) (hi : Integrable (fun y => ‖u y‖) ν) :
    Integrable u ν ∧ Integrable (u ∘ e) μ ∧ (∫ x, u (e x) ∂μ) = ∫ y, u y ∂ν :=
  let hu := (integrable_norm_iff hm).mp hi
  ⟨hu, h.integrable_comp_of_integrable hu, h.integral_comp' u⟩

theorem reflection : MeasurePreserving (fun x : ℝ => -x) volume volume :=
  Measure.measurePreserving_neg volume

end Measures

section Volume

variable {E H K M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E K} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    (e : Diffeomorph I J M N ∞)

private def transfer (X : MetricCoordinates I M) : MetricCoordinates J N where
  toFun := e ∘ X.toFun
  invFun := X.invFun ∘ e.symm
  source := X.source
  target := e.symm ⁻¹' X.target
  map_source' y hy := by simpa using X.map_source' hy
  map_target' _ h := X.map_target' h
  left_inv' _ h := by simp only [Function.comp_apply, Diffeomorph.symm_apply_apply, X.left_inv' h]
  right_inv' z hz := by
    change e (X.toFun (X.invFun (e.symm z))) = z
    rw [X.right_inv' hz, e.apply_symm_apply]
  source_borel := X.source_borel
  source_unique := X.source_unique
  target_open := X.target_open.preimage e.symm.continuous
  parametrization := (e.contMDiff.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp_contMDiffOn X.parametrization
  coordinates := X.coordinates.comp (e.symm.contMDiff.of_le (by simp)).contMDiffOn
    (fun _ hx => hx)

variable [FiniteDimensional ℝ E] {g : BilinearField I M} {k : BilinearField J N}

private theorem transfer_form (he : inducedField I J e k = g)
    (X : MetricCoordinates I M) {y : E} (hy : y ∈ X.source) :
    (transfer e X).form k y = X.form g y := by
  have hd : (transfer e X).paramD y =
      (mfderiv I J e (X.toFun y)).comp (X.paramD y) :=
    mfderiv_comp_mfderivWithin y (e.mdifferentiable (by simp) _)
      ((X.parametrization y hy).mdifferentiableWithinAt one_ne_zero)
      (X.source_unique y hy).uniqueMDiffWithinAt
  ext u v
  rw [MetricCoordinates.form_apply,hd,MetricCoordinates.form_apply,← he]
  rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology M] [SecondCountableTopology N]
    [IsManifold I 1 M] [IsManifold J 1 N]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Equality of metric volumes for any choices of orthonormal model
bases. This also applies to the induced metrics on two slices. -/
theorem metric_volume (hg : SmoothMetric I g) (hk : SmoothMetric J k)
    (he : inducedField I J e k = g) (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) :
    MeasurePreserving e (hg.volumeMeasure b) (hk.volumeMeasure c) := by
  rw [← hk.volumeMeasure_basis b c]
  refine ⟨e.continuous.measurable, ?_⟩
  let X := MetricCoordinates.preferred (M := M) I
  apply measure_ext_of_open_cover (fun x : M => (transfer e (X x)).target_open)
  · exact iUnion_eq_univ_iff.mpr fun y => ⟨e.symm y, mem_extChartAt_source _⟩
  intro x S hS hs
  have ht : e ⁻¹' S ⊆ (X x).target := fun p hp => by
    have h : e.symm (e p) ∈ (X x).target := hs hp
    rwa [e.symm_apply_apply] at h
  rw [Measure.map_apply e.continuous.measurable hS, hg.volumeMeasure_chart _ (X x)
    (e.continuous.measurable hS) ht, hk.volumeMeasure_chart _ (transfer e (X x)) hS hs]
  have hi : (transfer e (X x)).invFun '' S = (X x).invFun '' (e ⁻¹' S) := by
    change ((X x).invFun ∘ e.symm) '' S = _
    refine (image_image (X x).invFun (⇑e.symm) S).symm.trans ?_
    rw [show e.symm '' S = e ⁻¹' S from by
      ext p
      exact ⟨by rintro ⟨q,hq,rfl⟩; simpa using hq,
        fun hp => ⟨e p,hp,e.symm_apply_apply _⟩⟩]
  rw [hi]
  refine lintegral_congr_ae ?_
  have hsub : (X x).invFun '' (e ⁻¹' S) ⊆ (X x).source :=
    image_subset_iff.mpr fun _ hp => (X x).map_target' (ht hp)
  filter_upwards [(ae_restrict_mem (X x).source_measurable).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hsub))] with y hy
  unfold MetricCoordinates.density
  rw [transfer_form e he _ hy]

end Volume
end Curvature.Transport
