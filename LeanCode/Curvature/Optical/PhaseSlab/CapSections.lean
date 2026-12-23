import Curvature.Optical.PhaseSlab.CapIntegral
import Mathlib.Topology.VectorBundle.Basic

/-!
# Cap integrals with values in a Hermitian bundle

Definition `st:angular:cap-def` for amplitudes in a bundle of finite rank over an arbitrary base.
A jointly Borel amplitude which is bounded on the cap at every point has a cap integral which is a
Borel section. The components in a local trivialization are the cap integrals of the components of
the amplitude, so that they are Borel in the point.
-/

open Bundle Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab.SpectralCap

open Angular (Space Sphere σ)
open Coarea.Polar (radial)

variable (K : SpectralCap) {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] [MeasurableSpace W]
    {V : B → Type*} [TopologicalSpace (TotalSpace W V)] [∀ p, NormedAddCommGroup (V p)]
    [∀ p, InnerProductSpace ℂ (V p)] [FiberBundle W V] [VectorBundle ℂ W V]

omit [∀ p, InnerProductSpace ℂ (V p)] [VectorBundle ℂ W V] [NormedSpace ℂ W] in
/-- An amplitude over the base and the cap is jointly Borel if its components in every local
trivialization are Borel. -/
def BorelOn (a : ∀ p : B, Sphere → V p) : Prop :=
  ∀ (e : Trivialization W (TotalSpace.proj : TotalSpace W V → B)) [MemTrivializationAtlas e],
    Measurable fun z : e.baseSet × K.cap => (e ⟨z.1,a z.1 z.2⟩).2

omit [∀ p, InnerProductSpace ℂ (V p)] [VectorBundle ℂ W V] [NormedSpace ℂ W] in
/-- A section of the bundle is Borel if its components in every local trivialization are. -/
def BorelSection (s : ∀ p : B, V p) : Prop :=
  ∀ (e : Trivialization W (TotalSpace.proj : TotalSpace W V → B)) [MemTrivializationAtlas e],
    Measurable fun p : e.baseSet => (e ⟨p,s p⟩).2

variable {K W} {a : ∀ p : B, Sphere → V p} [FiniteDimensional ℂ W] [BorelSpace W]

/-- At every point the amplitude is a Borel function on the cap with values in the fibre. -/
theorem BorelOn.fibre (ha : K.BorelOn W a) (p : B) :
    AEStronglyMeasurable (a p) (σ.restrict K.cap) := by
  letI := FiniteDimensional.proper ℂ W
  let e := trivializationAt W V p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt W V p
  let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p hp
  have h1 : Measurable fun ω : K.cap => T (a p ω) := by
    have h2 : Measurable fun ω : K.cap => ((⟨p,hp⟩,ω) : e.baseSet × K.cap) :=
      measurable_prodMk_left
    exact (ha e).comp h2
  have h3 : AEStronglyMeasurable (fun ω => T (a p ω)) (σ.restrict K.cap) :=
    (aemeasurable_restrict_of_measurable_subtype K.cap_measurable h1).aestronglyMeasurable
  exact (T.symm.continuous.comp_aestronglyMeasurable h3).congr
    (.of_forall fun ω => T.symm_apply_apply (a p ω))

variable {h : K.data} {f : Space → ℂ} {φ : B → Sphere → ℝ}

/-- The cap integral of a jointly Borel amplitude is a Borel section. -/
theorem Represents.section_borel (H : K.Represents h f) (hφ : Measurable (Function.uncurry φ))
    (ha : K.BorelOn W a) (hb : ∀ p, ∃ M, ∀ ω ∈ K.cap, ‖a p ω‖ ≤ M) :
    BorelSection W fun p => K.integral (φ p) (a p) f := by
  letI := FiniteDimensional.proper ℂ W
  letI := FiniteDimensional.complete ℂ W
  intro e _
  have h1 : Measurable (Function.uncurry fun p : e.baseSet => φ p) :=
    hφ.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have h2 := integral_borel (f := f) (K := K) h1 (a := fun p ω => (e ⟨p,a p ω⟩).2) (ha e) H.borel
  have h3 : (fun p : e.baseSet => (e ⟨p,K.integral (φ p) (a p) f⟩).2) =
      fun p : e.baseSet => K.integral (φ p) (fun ω => (e ⟨p,a p ω⟩).2) f := funext fun p => by
    let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p p.2
    letI : FiniteDimensional ℂ (V p) := T.symm.toLinearEquiv.finiteDimensional
    letI := FiniteDimensional.complete ℂ (V p)
    obtain ⟨M,hM⟩ := hb p
    exact H.integral_map (hφ.of_uncurry_left) (ha.fibre p) hM T.toContinuousLinearMap
  rw [h3]
  exact h2

end Curvature.Optical.PhaseSlab.SpectralCap
