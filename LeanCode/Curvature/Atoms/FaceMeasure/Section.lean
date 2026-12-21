import Curvature.Atoms.FaceMeasure.Caps

/-!
# Spacelike sections and induced area

Lemma 105.1 (`st:fb156-1:face-measure`). The section is the actual
clock fibre of the face with the subspace topology. Its induced metric
uses the composite differential into spacetime. The inclusion into the
face has tangent image equal to the kernel of its restricted clock.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace

open Bel.Boundary
local notation "A" => 𝓡∂ 3
local notation "S" => 𝓘(ℝ,Plane)
local notation "R" => 𝓘(ℝ,ℝ)

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)

/-- The generator as an intrinsic vector on the face. -/
def generator (p : M) : TangentSpace A p := (h.tangent p).choose

theorem d_generator (p : M) : mfderiv A J j p (h.generator p) = h.L p :=
  (h.tangent p).choose_spec

variable [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]
    (s : ℝ)
local notation "P" => Section (t ∘ j) s
local notation "ι" => (Subtype.val : P → M)

include h

theorem section_tangent (p : P) : letI := (h.charts s).charted
    LinearMap.range (mfderiv S A ι p).toLinearMap =
      LinearMap.ker (mvfderiv A (t ∘ j) p.val).toLinearMap := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  let D := (mvfderiv A (t ∘ j) p.val).toLinearMap
  letI := tangent_finite A p.val
  letI := tangent_finite S p
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨v, rfl⟩
    have he : (t ∘ j) ∘ ι = fun _ => s := funext fun q => q.property
    have hc := mfderiv_comp p (h.smooth_time.mdifferentiable (by simp) p.val)
      ((h.charts s).smooth.mdifferentiable (by simp) p)
    rw [he, mfderiv_const] at hc
    exact (DFunLike.congr_fun hc v).symm
  · have H := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective D from h.time_surjective _),
      finrank_top, finrank_self, tangent_finrank] at H
    rw [LinearMap.finrank_range_of_inj ((h.charts s).immersion p), tangent_finrank]
    change finrank ℝ (LinearMap.ker D) ≤ finrank ℝ Plane
    simp [Plane, Sobolev.Domain] at H ⊢
    omega

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N] in
theorem section_embedding : Topology.IsEmbedding (j ∘ ι) :=
  h.embedding.comp Topology.IsEmbedding.subtypeVal

theorem section_smooth : letI := (h.charts s).charted
    ContMDiff S J ∞ (j ∘ ι) := by
  letI := (h.charts s).charted
  exact h.smooth.comp (h.charts s).smooth

theorem section_immersion (p : P) : letI := (h.charts s).charted
    Function.Injective (mfderiv S J (j ∘ ι) p) := by
  letI := (h.charts s).charted
  rw [mfderiv_comp _ (h.smooth.mdifferentiable (by simp) _)
    ((h.charts s).smooth.mdifferentiable (by simp) p)]
  exact (h.immersion _).comp ((h.charts s).immersion p)

/-- The induced metric is positive since the clock is constant on the
section and the inclusion into spacetime is immersive. -/
theorem section_metric : letI := (h.charts s).charted
    IsRiemannian S (inducedField S J (j ∘ ι) g) := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  let G := inducedField S J (j ∘ ι) g
  have hp (p : P) (v : TangentSpace S p) (hv : v ≠ 0) : 0 < G p v v := by
    obtain ⟨_, hb⟩ := h.metric.frame ((j ∘ ι) p)
    exact h.metric.toSmoothMetric.level_pos hb (h.timelike _)
      (level_tangent_in_kernel h.clock ((h.section_smooth s).mdifferentiable (by simp) p)
        (fun q => q.property) v)
      ((map_ne_zero_iff _ (h.section_immersion s p)).mpr hv)
  refine ⟨smooth_inducedField h.metric.toSmoothMetric
    ((h.section_smooth s).mdifferentiable (by simp))
    (chartExtensions_of_smooth (h.section_smooth s)) ?_, hp⟩
  intro p v w he
  by_contra hn
  have H := hp p (v - w) (sub_ne_zero.mpr hn)
  change G p v = G p w at he
  rw [map_sub (G p), he, sub_self, zero_apply] at H
  exact lt_irrefl _ H

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Riemannian area of a full clock section, including either cap. -/
def area : Measure P := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  letI : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact (h.section_metric s).toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 2) ℝ)

theorem area_empty [IsEmpty P] : h.area s = 0 := by
  ext d _
  rw [Set.eq_empty_of_isEmpty d, measure_empty, measure_empty]

theorem area_properties :
    IsLocallyFiniteMeasure (h.area s) ∧ (∀ K, IsCompact K → h.area s K < ⊤) ∧
      SigmaFinite (h.area s) := by
  letI := (h.charts s).charted
  letI := (h.charts s).manifold
  letI : SecondCountableTopology P := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact (h.section_metric s).toSmoothMetric.volumeMeasure_properties _

end Curvature.Atoms.NullFace
