import Curvature.Heat.Hermitian.Complexification.Smooth

/-!
# Real and imaginary sections of a complexified bundle

In `st:fm039-1:closed-gradient-form` the real case uses the ordinary
complexification. Both the Borel and the square-integrability conditions
can be read separately on the two original real sections.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set Topology
open scoped Bundle ContDiff InnerProductSpace Manifold

noncomputable section

namespace Curvature.Heat.Hermitian.Complexification

open Hilbert.Sections Sobolev Complexified Plane.Fibre

variable {M : Type*} [TopologicalSpace M] (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    (V : M → Type*) [TopologicalSpace (TotalSpace A V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [∀ x, FiniteDimensional ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V]

theorem continuous_parts :
    Continuous (fun z : TotalSpace (A × A) (Fibres V) =>
      TotalSpace.mk' A z.1 (realPart _ z.2)) ∧
    Continuous (fun z : TotalSpace (A × A) (Fibres V) =>
      TotalSpace.mk' A z.1 (imag z.2)) := by
  have hi := fun p : TotalSpace (A × A) (Fibres V) =>
    ((FiberBundle.continuousAt_totalSpace (A × A) id).mp (continuousAt_id (x := p)))
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro p
    rw [FiberBundle.continuousAt_totalSpace A]
    exact ⟨(hi p).1,(hi p).2.fst⟩
  · apply continuous_iff_continuousAt.mpr
    intro p
    rw [FiberBundle.continuousAt_totalSpace A]
    exact ⟨(hi p).1,(hi p).2.snd⟩

variable [SecondCountableTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [FiniteDimensional ℝ A]

theorem measurable_iff (s : ∀ x, Fibres V x) :
    MeasurableSection (A × A) s ↔ MeasurableSection A (fun x => realPart _ (s x)) ∧
      MeasurableSection A (fun x => imag (s x)) := by
  constructor
  · intro hs
    exact ⟨(continuous_parts A V).1.borel_measurable.comp hs,
      (continuous_parts A V).2.borel_measurable.comp hs⟩
  · rintro ⟨hr,hi⟩
    apply (measurableSection_iff _).mpr
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    letI : MeasurableSpace A := borel A
    letI : BorelSpace A := ⟨rfl⟩
    exact ((hr.coordinates (trivializationAt A V a)).prodMk
      (hi.coordinates (trivializationAt A V a))).mono le_rfl OpensMeasurableSpace.borel_le

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    (I : ModelWithCorners ℝ D H) [ChartedSpace H M] [ContMDiffVectorBundle ∞ A V I]
    [IsContMDiffRiemannianBundle I ∞ A V]

def coordinates : Coordinates (A × A) (Fibres V) (finrank ℝ (A × A)) :=
  letI : ∀ x, InnerProductSpace ℝ (Fibres V x) := fun _ => InnerProductSpace.complexToReal
  (smoothAction A V I).coordinates

include I in
theorem mem_iff (μ : Measure M) (s : ∀ x, Fibres V x) :
    MemL2 (A × A) μ s ↔ MemL2 A μ (fun x => realPart _ (s x)) ∧
      MemL2 A μ (fun x => imag (s x)) := by
  obtain ⟨U⟩ := measurable_frame (V := V) I (finBasis ℝ A)
  constructor
  · rintro ⟨hm,h⟩
    obtain ⟨hr,hi⟩ := (measurable_iff A V s).mp hm
    refine ⟨⟨hr,h.mono' (U.measurable_norm hr).aestronglyMeasurable ?_⟩,
      ⟨hi,h.mono' (U.measurable_norm hi).aestronglyMeasurable ?_⟩⟩
    · exact .of_forall fun x => (norm_norm _).le.trans (norm_realPart_le (s x))
    · refine .of_forall fun x => (norm_norm _).le.trans ?_
      have he := Plane.Fibre.norm_sq (s x)
      exact le_of_sq_le_sq (he.ge.trans' (le_add_of_nonneg_left (sq_nonneg _))) (norm_nonneg _)
  · rintro ⟨hr,hi⟩
    have hm := (measurable_iff A V s).mpr ⟨hr.1,hi.1⟩
    letI : ∀ x, InnerProductSpace ℝ (Fibres V x) := fun _ => InnerProductSpace.complexToReal
    refine ⟨hm,(hr.2.add hi.2).mono'
      ((coordinates A V I).frame.measurable_norm hm).aestronglyMeasurable ?_⟩
    refine .of_forall fun x => (norm_norm _).le.trans ?_
    change ‖s x‖ ≤ ‖realPart _ (s x)‖ + ‖imag (s x)‖
    have hb := norm_add_le (embed (realPart _ (s x))) (Complex.I • embed (imag (s x)))
    rw [← ofPair, Plane.Fibre.assemble, norm_smul, Complex.norm_I, one_mul,
      LinearIsometry.norm_map, LinearIsometry.norm_map] at hb
    exact hb

end Curvature.Heat.Hermitian.Complexification
