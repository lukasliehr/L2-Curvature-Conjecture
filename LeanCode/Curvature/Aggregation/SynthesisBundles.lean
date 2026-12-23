import Curvature.Aggregation.Synthesis

/-!
# Synthesis with values in a tensor bundle

Definition `st:gp1-s136:spectral` for an arbitrary complex vector bundle of finite rank over the
slab with norms on the fibres. This includes all the mixed spacetime tensor bundles. A jointly Borel
amplitude over the slab and the angles is Borel in every local trivialization. The components of
the synthesis in a trivialization are the syntheses of the components.
-/

open Bundle Filter IsManifold Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Aggregation.Spectral

open Angular (Space Sphere ChartPlane σ)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.PhaseSlab (space phase_borel SpectralCap)
open Optical.PhaseSlab.SpectralCap (BorelSection)

section Base

variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℂ W] [MeasurableSpace W] {V : B → Type*} [TopologicalSpace (TotalSpace W V)]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)] [FiberBundle W V]
    [VectorBundle ℂ W V]

omit [∀ p, NormedSpace ℂ (V p)] [VectorBundle ℂ W V] [NormedSpace ℂ W] in
/-- A Borel section of the pullback of the bundle to the product of the base with the sphere, with
norm bounded on `K × 𝕊²` for every compact `K`. -/
structure BundleAmplitude (a : ∀ p : B, Sphere → V p) : Prop where
  borel : ∀ (e : Trivialization W (TotalSpace.proj : TotalSpace W V → B))
    [MemTrivializationAtlas e], Measurable fun z : e.baseSet × Sphere => (e ⟨z.1,a z.1 z.2⟩).2
  bounded : ∀ K : Set B, IsCompact K → ∃ C, ∀ p ∈ K, ∀ θ, ‖a p θ‖ ≤ C

variable {W} [FiniteDimensional ℂ W] [BorelSpace W] {a : ∀ p : B, Sphere → V p}

theorem BundleAmplitude.fibre (ha : BundleAmplitude W a) (p : B) : StronglyMeasurable (a p) := by
  letI := FiniteDimensional.proper ℂ W
  let e := trivializationAt W V p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt W V p
  let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p hp
  have h1 : Measurable fun θ : Sphere => T (a p θ) := by
    have h2 : Measurable fun θ : Sphere => ((⟨p,hp⟩,θ) : e.baseSet × Sphere) :=
      measurable_prodMk_left
    exact (ha.borel e).comp h2
  have h3 : a p = fun θ => T.symm (T (a p θ)) := funext fun θ => (T.symm_apply_apply (a p θ)).symm
  rw [h3]
  exact T.symm.continuous.comp_stronglyMeasurable h1.stronglyMeasurable

variable {φ : B → Sphere → ℝ} {Q : Set Space} {h : Space → ℂ}

theorem BundleAmplitude.converges (ha : BundleAmplitude W a) (d : Datum Q h) (hQ : Support Q)
    (hφ : Measurable (Function.uncurry φ)) (p : B) : Converges (φ p) (a p) h := by
  letI := FiniteDimensional.complete ℂ W
  let e := trivializationAt W V p
  let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p (mem_baseSet_trivializationAt W V p)
  letI : FiniteDimensional ℂ (V p) := T.symm.toLinearEquiv.finiteDimensional
  letI := FiniteDimensional.complete ℂ (V p)
  obtain ⟨C,hC⟩ := ha.bounded {p} isCompact_singleton
  exact d.converges hQ hφ.of_uncurry_left (ha.fibre p) (hC p (mem_singleton p))

theorem BundleAmplitude.synthesis_borel (ha : BundleAmplitude W a) (d : Datum Q h)
    (hQ : Support Q) (hφ : Measurable (Function.uncurry φ)) :
    BorelSection W fun p => synthesis (φ p) (a p) h := by
  letI := FiniteDimensional.proper ℂ W
  letI := FiniteDimensional.complete ℂ W
  intro e _
  have h1 : Measurable (Function.uncurry fun p : e.baseSet => φ p) :=
    Measurable.comp (g := Function.uncurry φ) (f := fun z : e.baseSet × Sphere => (z.1.val,z.2)) hφ
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : e.baseSet =>
      synthesis (φ p) (fun θ => (e ⟨p,a p θ⟩).2) h :=
    (Spectral.synthesis_borel h1 (a := fun (p : e.baseSet) θ => (e ⟨p,a p θ⟩).2)
      (ha.borel e).stronglyMeasurable d.borel).measurable
  have h3 : (fun p : e.baseSet => (e ⟨p,synthesis (φ p) (a p) h⟩).2) =
      fun p : e.baseSet => synthesis (φ p) (fun θ => (e ⟨p,a p θ⟩).2) h := funext fun p => by
    let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p p.2
    letI : FiniteDimensional ℂ (V p) := T.symm.toLinearEquiv.finiteDimensional
    letI := FiniteDimensional.complete ℂ (V p)
    exact synthesis_map T.toContinuousLinearMap (ha.converges d hQ hφ p).frequency
  rw [h3]
  exact h2

end Base

section Slab

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {D : NormalSlab J E M} (P : PositivePhase D ChartPlane (univ : Set Sphere))
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [MeasurableSpace W] [BorelSpace W] {V : ↥(space J M) → Type*}
    [TopologicalSpace (TotalSpace W V)] [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    [FiberBundle W V] [VectorBundle ℂ W V] {a : ∀ p, Sphere → V p} {Q : Set Space} {h : Space → ℂ}

/-- Definition `st:gp1-s136:spectral` for a complex tensor bundle over the slab. Both integrals
converge absolutely at every point, agree and depend only on the class of the datum. The synthesis
is a Borel section over the slab and over every slice. -/
theorem bundle_spec (ha : BundleAmplitude W a) (d : Datum Q h) (hQ : Support Q) :
    let φ (p : ↥(space J M)) (θ : Sphere) : ℝ := P.u (p.1.1,p.1.2,θ)
    (∀ p, Converges (φ p) (a p) h) ∧ BorelSection W (fun p => synthesis (φ p) (a p) h) ∧
    ∀ (t : ℝ) (ht : t ∈ J.carrier)
      (e : Trivialization W (TotalSpace.proj : TotalSpace W V → ↥(space J M)))
      [MemTrivializationAtlas e],
      Measurable fun x : {x : M // (⟨(t,x),ht,mem_univ x⟩ : ↥(space J M)) ∈ e.baseSet} =>
        (e ⟨⟨(t,x),ht,mem_univ _⟩,
          synthesis (φ ⟨(t,x),ht,mem_univ _⟩) (a ⟨(t,x),ht,mem_univ _⟩) h⟩).2 := by
  intro φ
  have hφ : Measurable (Function.uncurry φ) := phase_borel P
  have hs := ha.synthesis_borel d hQ hφ
  refine ⟨ha.converges d hQ hφ,hs,fun t ht e _ => ?_⟩
  have h1 : Measurable fun x : {x : M // (⟨(t,x),ht,mem_univ x⟩ : ↥(space J M)) ∈ e.baseSet} =>
      (⟨⟨(t,x),ht,mem_univ _⟩,x.2⟩ : e.baseSet) :=
    ((measurable_const.prodMk measurable_subtype_coe).subtype_mk).subtype_mk
  exact (hs e).comp h1

end Slab

end Curvature.Aggregation.Spectral
