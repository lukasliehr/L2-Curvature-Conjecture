import Curvature.Green.Conventions.Components
import Curvature.Measure.Representative

/-!
# Borel representatives for completed sections

Definition `st:green:conventions` (1). A countable cover by bundle
charts gives a countable base of the total space. Choose a measurable
representative of the total-space map and replace it by the zero
section on one Borel null set. The result lies in the correct fibre
everywhere, with the same exceptional set for all frame coefficients.
-/

open Filter MeasureTheory Set Bundle FiberBundle Module TopologicalSpace
open scoped Bundle ContDiff Topology Manifold RealInnerProductSpace ENNReal
noncomputable section

namespace Curvature.Green

open Hilbert.Sections

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] {ι : Type*} {k : ℕ∞ω}
    {v : ι → ∀ x, V x} {O : Set M} {s : ∀ x, V x}

variable [SecondCountableTopology M]

omit [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
theorem total_second_countable : SecondCountableTopology (TotalSpace F V) := by
  letI := FiniteDimensional.proper_real F
  let W (p : M) := (trivializationAt F V p).baseSet
  obtain ⟨A,hA,hU⟩ := isOpen_iUnion_countable W
    (fun p => (trivializationAt F V p).open_baseSet)
  letI : Countable A := hA.to_subtype
  let e (i : A) := trivializationAt F V i.val
  let U (i : A) := (e i).source
  letI (i : A) : SecondCountableTopology (U i) :=
    (e i).toOpenPartialHomeomorph.toHomeomorphSourceTarget.isEmbedding.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := U) (fun i => (e i).open_source) ?_
  apply iUnion_eq_univ_iff.mpr
  intro z
  have hh : z.1 ∈ ⋃ i ∈ A, W i := by
    rw [hU]
    exact mem_iUnion.mpr ⟨_,mem_baseSet_trivializationAt F V z.1⟩
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hh
  exact ⟨⟨i,hi⟩,(e ⟨i,hi⟩).mem_source.mpr hz⟩

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

def CompletionSection (F : Type*) [TopologicalSpace (TotalSpace F V)] (μ : Measure M)
    (s : ∀ x, V x) : Prop :=
  @NullMeasurable M (TotalSpace F V) _ (borel _) (fun x => TotalSpace.mk' F x (s x)) μ

theorem section_representative (hs : CompletionSection F μ s) :
    ∃ (s' : ∀ x, V x) (A : Set M), MeasurableSection F s' ∧ MeasurableSet A ∧ μ A = 0 ∧
      (∀ x ∉ A, s' x = s x) ∧ (∀ x ∈ A, s' x = 0) := by
  classical
  letI : MeasurableSpace (TotalSpace F V) := borel _
  letI : BorelSpace (TotalSpace F V) := ⟨rfl⟩
  letI : SecondCountableTopology (TotalSpace F V) := total_second_countable
  obtain ⟨f,hf,he⟩ := exists_measurable_representative hs
  rw [Filter.EventuallyEq,ae_iff] at he
  obtain ⟨A,ha,hm,hA⟩ := exists_measurable_superset μ
    {x | ¬TotalSpace.mk' F x (s x) = f x}
  let s' : ∀ x, V x := fun x => if x ∈ A then 0 else s x
  have h₀ : Measurable (zeroSection F V) :=
    (Trivialization.continuous_zeroSection ℝ).measurable
  refine ⟨s',A,?_,hm,hA.trans he,fun x hx => if_neg hx,fun x hx => if_pos hx⟩
  have hh : (fun x => TotalSpace.mk' F x (s' x)) = A.piecewise (zeroSection F V) f := by
    funext x
    by_cases hx : x ∈ A
    · simp [s',hx,zeroSection]
    · simp only [s',if_neg hx,piecewise_eq_of_notMem _ _ _ hx]
      exact not_not.mp (mt (@ha x) hx)
  unfold MeasurableSection
  rw [hh]
  exact h₀.piecewise hm hf

theorem borel_section (hs : CompletionSection F μ s) :
    ∃ s' : ∀ x, V x, MeasurableSection F s' ∧ ∀ᵐ x ∂μ, s x = s' x := by
  obtain ⟨s',A,hm,_,hn,he,_⟩ := section_representative hs
  exact ⟨s',hm,(ae_iff.mpr (measure_mono_null (fun x hx => by
    by_contra h
    exact hx (he x h).symm) hn))⟩

variable [ContMDiffVectorBundle ∞ F V I]

theorem completion_iff_components :
    CompletionSection F μ s ↔
      ∀ O : Set M, IsOpen O → ∀ v : Fin (finrank ℝ F) → ∀ x, V x,
        ∀ h : IsLocalFrameOn I F ∞ v O, ∀ i, NullMeasurable (fun x => h.coeff i x (s x)) μ := by
  have hb : ∀ s : Set M, MeasurableSet[borel M] s → NullMeasurableSet s μ :=
    fun _ h => (OpensMeasurableSpace.borel_le _ h).nullMeasurableSet
  letI c : MeasurableSpace M := (inferInstance : MeasurableSpace (NullMeasurableSpace M μ))
  letI : OpensMeasurableSpace M := ⟨hb⟩
  exact measurable_iff_components (I := I) (F := F) (s := s)

end Curvature.Green
