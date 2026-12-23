import Curvature.Aggregation.TensorCoarea.Moment
import Curvature.Aggregation.SynthesisBundles
import Curvature.Hilbert.Sections.Measurable

/-!
# Amplitudes in a Hermitian bundle

Lemma `st:fm136-5:tensor-coarea`, the measurability. The amplitude is a jointly Borel section over
the base times a Borel set `E` of angles of a complex vector bundle of finite rank, bounded in the
angle at every base point. No bound in the base point is assumed. The norms on the fibres are
continuous on the total space, which holds for every Hermitian metric. In a trivialization the
components of the synthesis are the syntheses of the components, and the length is a continuous
function of the components. Countably many trivializations cover the base.
-/

open Bundle Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.TensorCoarea

open Angular (Space Sphere σ)
open Spectral (F integrand synthesis synthesis_map)
open Optical.PhaseSlab.SpectralCap (BorelSection)

/-- A function which is Borel on the product with `E` extends by zero to a Borel function. -/
theorem extend_borel {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    [Zero W] {E : Set Y} (hE : MeasurableSet E) {f : X → Y → W}
    (hf : Measurable fun z : X × E => f z.1 z.2) :
    Measurable (Function.uncurry fun x => E.indicator (f x)) := by
  have hS : MeasurableSet ((univ : Set X) ×ˢ E) := MeasurableSet.univ.prod hE
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · have h1 : Measurable fun z : ↥((univ : Set X) ×ˢ E) => ((z.1.1,⟨z.1.2,z.2.2⟩) : X × E) :=
      (measurable_fst.comp measurable_subtype_coe).prodMk
        (measurable_snd.comp measurable_subtype_coe).subtype_mk
    refine (congrArg Measurable (funext fun z => ?_)).mpr (hf.comp h1)
    exact indicator_of_mem z.2.2 _
  · refine (congrArg Measurable (funext fun z => ?_)).mpr (measurable_const (a := (0:W)))
    exact indicator_of_notMem (fun h => z.2 ⟨mem_univ _,h⟩) _

/-- The version without a parameter. -/
theorem indicator_borel {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W] [Zero W] {E : Set Y}
    (hE : MeasurableSet E) {f : Y → W} (hf : Measurable fun y : E => f y) :
    Measurable (E.indicator f) :=
  (extend_borel (X := Unit) (f := fun _ => f) hE (hf.comp measurable_snd)).comp
    (measurable_prodMk_left (x := ()))

variable {B : Type*} [TopologicalSpace B] [MeasurableSpace B] (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℂ W] [MeasurableSpace W] {V : B → Type*} [TopologicalSpace (TotalSpace W V)]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)] [FiberBundle W V]
    [VectorBundle ℂ W V] {E : Set Sphere}

omit [∀ p, NormedSpace ℂ (V p)] [VectorBundle ℂ W V] [NormedSpace ℂ W] in
/-- A section of the pullback of the bundle to the product of the base with `E`. It is Borel in
every local trivialization and bounded in the angle at every base point. The values at the angles
off `E` are irrelevant. -/
structure AngularSection (E : Set Sphere) (J : ∀ p : B, Sphere → V p) : Prop where
  borel : ∀ (e : Trivialization W (TotalSpace.proj : TotalSpace W V → B))
    [MemTrivializationAtlas e], Measurable fun z : e.baseSet × E => (e ⟨z.1,J z.1 z.2⟩).2
  bounded : ∀ p, ∃ C, ∀ ω ∈ E, ‖J p ω‖ ≤ C

omit [MeasurableSpace B] [MeasurableSpace W] in
/-- The components of the extension by zero. -/
theorem component_indicator (e : Trivialization W (TotalSpace.proj : TotalSpace W V → B))
    [MemTrivializationAtlas e] {p : B} (hp : p ∈ e.baseSet) (a : Sphere → V p) (ω : Sphere) :
    (e ⟨p,E.indicator a ω⟩).2 = E.indicator (fun ω => (e ⟨p,a ω⟩).2) ω := by
  let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p hp
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,indicator_of_mem hω]
  · rw [indicator_of_notMem hω,indicator_of_notMem hω]
    exact T.map_zero

variable {W} [BorelSpace W]

section Norm

variable [BorelSpace B] [SecondCountableTopology B] [FiniteDimensional ℂ W]

omit [∀ p, NormedSpace ℂ (V p)] [VectorBundle ℂ W V] in
/-- For norms which are continuous on the total space, the length of a Borel section, also with a
parameter, is Borel. -/
theorem norm_borel (hV : Continuous fun v : TotalSpace W V => ‖v.2‖) {Y : Type*}
    [MeasurableSpace Y] {s : ∀ p : B, Y → V p}
    (hs : ∀ (e : Trivialization W (TotalSpace.proj : TotalSpace W V → B))
      [MemTrivializationAtlas e], Measurable fun z : e.baseSet × Y => (e ⟨z.1,s z.1 z.2⟩).2) :
    Measurable fun z : B × Y => ‖s z.1 z.2‖ := by
  letI := FiniteDimensional.proper ℂ W
  obtain ⟨T,hT,hc⟩ := TopologicalSpace.countable_cover_nhds fun p : B =>
    (trivializationAt W V p).open_baseSet.mem_nhds (mem_baseSet_trivializationAt W V p)
  haveI := hT.to_subtype
  refine Hilbert.Sections.measurable_cover
    (fun p : T => (trivializationAt W V p.1).baseSet ×ˢ (univ : Set Y))
    (fun p => (trivializationAt W V p.1).open_baseSet.measurableSet.prod .univ) (fun z => ?_)
    fun p => ?_
  · obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp (hc.symm ▸ mem_univ z.1 : z.1 ∈ ⋃ p ∈ T, _)
    exact ⟨⟨p,hp⟩,hz,mem_univ _⟩
  · let e := trivializationAt W V p.1
    have h1 : ContinuousOn (fun z : B × W => ‖e.symm z.1 z.2‖) (e.baseSet ×ˢ univ) :=
      hV.comp_continuousOn e.continuousOn_symm
    have h2 : Measurable fun z : ↥(e.baseSet ×ˢ (univ : Set W)) => ‖e.symm z.1.1 z.1.2‖ :=
      h1.restrict.measurable
    have h3 : Measurable fun z : ↥(e.baseSet ×ˢ (univ : Set Y)) =>
        ((⟨z.1.1,z.2.1⟩,z.1.2) : e.baseSet × Y) :=
      (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
        (measurable_snd.comp measurable_subtype_coe)
    have h4 : Measurable fun z : ↥(e.baseSet ×ˢ (univ : Set Y)) =>
        (⟨(z.1.1,(e ⟨z.1.1,s z.1.1 z.1.2⟩).2),z.2.1,mem_univ _⟩ :
          ↥(e.baseSet ×ˢ (univ : Set W))) :=
      ((measurable_fst.comp measurable_subtype_coe).prodMk ((hs e).comp h3)).subtype_mk
    refine (congrArg Measurable (funext fun z => ?_)).mpr (h2.comp h4)
    exact congrArg norm (e.symm_apply_apply_mk z.2.1 _).symm

omit [∀ p, NormedSpace ℂ (V p)] [VectorBundle ℂ W V] in
/-- The length of a Borel section is Borel. -/
theorem section_norm (hV : Continuous fun v : TotalSpace W V => ‖v.2‖) {s : ∀ p : B, V p}
    (hs : BorelSection W s) : Measurable fun p => ‖s p‖ := by
  have h1 := norm_borel hV (Y := Unit) (s := fun p _ => s p) fun e _ => (hs e).comp measurable_fst
  exact h1.comp (measurable_id.prodMk (measurable_const (a := ())))

end Norm

namespace AngularSection

variable [FiniteDimensional ℂ W] {J : ∀ p : B, Sphere → V p} (hJ : AngularSection W E J)
    (hE : MeasurableSet E)
include hJ hE

omit [BorelSpace W] [FiniteDimensional ℂ W] in
/-- The extension by zero is jointly Borel. -/
theorem extension (e : Trivialization W (TotalSpace.proj : TotalSpace W V → B))
    [MemTrivializationAtlas e] :
    Measurable fun z : e.baseSet × Sphere => (e ⟨z.1,E.indicator (J z.1) z.2⟩).2 := by
  refine (congrArg Measurable (funext fun z => ?_)).mpr
    (extend_borel hE (f := fun (p : e.baseSet) ω => (e ⟨p,J p ω⟩).2) (hJ.borel e))
  exact component_indicator W e z.1.2 (J z.1) z.2

theorem fibre (p : B) : StronglyMeasurable (E.indicator (J p)) := by
  letI := FiniteDimensional.proper ℂ W
  let e := trivializationAt W V p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt W V p
  let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p hp
  have h1 : Measurable fun ω : Sphere => T (E.indicator (J p) ω) := by
    have h2 : Measurable fun ω : Sphere => ((⟨p,hp⟩,ω) : e.baseSet × Sphere) :=
      measurable_prodMk_left
    exact (hJ.extension hE e).comp h2
  have h3 : E.indicator (J p) = fun ω => T.symm (T (E.indicator (J p) ω)) :=
    funext fun ω => (T.symm_apply_apply _).symm
  rw [h3]
  exact T.symm.continuous.comp_stronglyMeasurable h1.stronglyMeasurable

variable {φ : B → Sphere → ℝ} {g : Space → ℂ} (d : Moment E g)
    (hφ : Measurable (Function.uncurry φ))
include d hφ

/-- The frequency integral converges absolutely at every base point. -/
theorem integrable (p : B) : Integrable (integrand (φ p) (J p) g) volume :=
  d.integrable hφ.of_uncurry_left (hJ.fibre hE p) (hJ.bounded p)

/-- The angular Cauchy--Schwarz inequality at every base point. -/
theorem point_square (p : B) : ‖synthesis (φ p) (J p) g‖ₑ^2 ≤
    σ E * ∫⁻ ω in E, ‖J p ω‖ₑ^2 * ‖F g (φ p ω) ω‖ₑ^2 ∂σ := by
  letI := FiniteDimensional.complete ℂ W
  let e := trivializationAt W V p
  let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p (mem_baseSet_trivializationAt W V p)
  letI : FiniteDimensional ℂ (V p) := T.symm.toLinearEquiv.finiteDimensional
  letI := FiniteDimensional.complete ℂ (V p)
  exact d.point_square hφ.of_uncurry_left (hJ.fibre hE p) (hJ.bounded p) hE

/-- The synthesis is a Borel section. -/
theorem synthesis_borel : BorelSection W fun p => synthesis (φ p) (J p) g := by
  letI := FiniteDimensional.proper ℂ W
  letI := FiniteDimensional.complete ℂ W
  intro e _
  have h1 : Measurable (Function.uncurry fun p : e.baseSet => φ p) :=
    Measurable.comp (g := Function.uncurry φ) (f := fun z : e.baseSet × Sphere => (z.1.val,z.2)) hφ
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun p : e.baseSet =>
      synthesis (φ p) (fun ω => (e ⟨p,E.indicator (J p) ω⟩).2) g :=
    (Spectral.synthesis_borel h1 (a := fun (p : e.baseSet) ω => (e ⟨p,E.indicator (J p) ω⟩).2)
      (hJ.extension hE e).stronglyMeasurable d.borel).measurable
  refine (congrArg Measurable (funext fun p => ?_)).mpr h2
  let T : V p ≃L[ℂ] W := e.continuousLinearEquivAt ℂ p p.2
  letI : FiniteDimensional ℂ (V p) := T.symm.toLinearEquiv.finiteDimensional
  letI := FiniteDimensional.complete ℂ (V p)
  have h3 := hJ.integrable hE d hφ p
  rw [← d.integrand_indicator] at h3
  exact (congrArg T (d.synthesis_indicator (φ p) (J p))).symm.trans
    (synthesis_map T.toContinuousLinearMap h3)

end AngularSection

end Curvature.Aggregation.TensorCoarea
