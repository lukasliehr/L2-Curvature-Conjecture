import Curvature.Heat.Hermitian.Bundle
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Compact smooth tests separate measurable bundle pairings

Lemma 36.1 (`st:fm039-1:closed-gradient-form`). A real-linear
functional on each fibre vanishes a.e. if its integrals against
all compact smooth sections vanish. First allow scalar multipliers,
then take finitely many local test sections on each member of a
countable cover. The same proof applies to the hom bundle.
-/

open Filter MeasureTheory Bundle FiberBundle Module Set TopologicalSpace
open scoped Bundle ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Curvature.Heat.Hermitian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {V : M → Type*} [TopologicalSpace (TotalSpace A V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [FiberBundle A V] [VectorBundle ℝ A V] [ContMDiffVectorBundle ∞ A V I]

private theorem spanning_tests (a : M) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ ∃ t : Fin (finrank ℝ A) → ∀ x, V x,
      (∀ i, ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (t i x)) ∧
        Supported (t i)) ∧
      ∀ x ∈ U, ⊤ ≤ Submodule.span ℝ (Set.range (fun i => t i x)) := by
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let e := trivializationAt A V a
  let v := e.localFrame (finBasis ℝ A)
  have hv : IsLocalFrameOn I A ∞ v e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet I ∞ (finBasis ℝ A)
  have ha : a ∈ e.baseSet := mem_baseSet_trivializationAt A V a
  obtain ⟨K,hK,hi,hs⟩ := exists_compact_between isCompact_singleton e.open_baseSet
    (singleton_subset_iff.mpr ha)
  obtain ⟨χ,hχ,hz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    isClosed_singleton hi
  obtain ⟨U,ho,hu,he⟩ := mem_nhdsSet_iff_exists.mp hχ
  have ht : tsupport χ ⊆ e.baseSet :=
    (closure_minimal (Function.support_subset_iff'.mpr hz) hK.isClosed).trans hs
  refine ⟨U ∩ e.baseSet,ho.inter e.open_baseSet,⟨hu (mem_singleton _),ha⟩,
    fun i x => χ x • v i x,fun i => ⟨?_,K,hK,?_⟩,?_⟩
  · exact χ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet ht (hv.contMDiffOn i)
  · intro x hx
    simp only [hz x hx,zero_smul]
  · intro x hx
    simp only [show χ x = 1 from he hx.1,one_smul]
    exact hv.generating hx.2

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- The smooth scalar fundamental lemma is applied with the given
Borel measure. No chart change is needed for the scalar pairings. -/
theorem separate (L : ∀ x, V x →ₗ[ℝ] ℝ)
    (h : ∀ s : ∀ x, V x,
      ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (s x)) → Supported s →
      Integrable (fun x => L x (s x)) μ ∧ (∫ x, L x (s x) ∂μ) = 0) :
    ∀ᵐ x ∂μ, ∀ v, L x v = 0 := by
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have ht (s : ∀ x, V x)
      (hs : ContMDiff I (I.prod 𝓘(ℝ,A)) ∞ (fun x => TotalSpace.mk' A x (s x)))
      (hk : Supported s) : ∀ᵐ x ∂μ, L x (s x) = 0 := by
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      (h s hs hk).1.locallyIntegrable fun φ hφ _ => ?_
    have hp : Supported (φ • s) := by
      obtain ⟨K,hK,he⟩ := hk
      exact ⟨K,hK,fun x hx => by change φ x • s x = 0; rw [he _ hx,smul_zero]⟩
    have hh : (∫ x, L x (φ x • s x) ∂μ) = 0 := (h _ (hφ.smul_section hs) hp).2
    simpa only [map_smul] using hh
  choose U ho ha t hs hu using spanning_tests I A (V := V)
  obtain ⟨J,hJ,hcover⟩ := isOpen_iUnion_countable U ho
  have hzero (a : M) : ∀ᵐ x ∂μ, x ∈ U a → ∀ v, L x v = 0 := by
    have hh : ∀ᵐ x ∂μ, ∀ i, L x (t a i x) = 0 :=
      ae_all_iff.mpr fun i => ht _ (hs a i).1 (hs a i).2
    filter_upwards [hh] with x hx hxa v
    have hker : Submodule.span ℝ (Set.range (fun i => t a i x)) ≤ (L x).ker := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact hx i
    exact hker (hu a x hxa (show v ∈ (⊤ : Submodule ℝ (V x)) from trivial))
  have hall : ∀ᵐ x ∂μ, ∀ a ∈ J, x ∈ U a → ∀ v, L x v = 0 :=
    (ae_ball_iff hJ).mpr fun a _ => hzero a
  filter_upwards [hall] with x hx
  have hm : x ∈ ⋃ i ∈ J, U i := by rw [hcover]; exact mem_iUnion.mpr ⟨x,ha x⟩
  obtain ⟨a,hj,he⟩ := mem_iUnion₂.mp hm
  exact hx a hj he

/-- It suffices to separate vectors orthogonal to the actual test
classes. This works over either field. -/
theorem dense_of_integral_pairing {𝕜 S Q : Type*} [RCLike 𝕜]
    [AddCommGroup S] [Module 𝕜 S] [NormedAddCommGroup Q] [InnerProductSpace 𝕜 Q]
    [CompleteSpace Q] (T : S →ₗ[𝕜] Q) (h : ∀ q, (∀ s, ⟪q,T s⟫_𝕜 = 0) → q = 0) :
    DenseRange T := by
  change Dense (T.range : Set Q)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure,Submodule.orthogonal_eq_top_iff]
  apply eq_bot_iff.mpr
  intro q hq
  change q = 0
  exact h q fun s => (T.range.mem_orthogonal' q).mp hq _ (LinearMap.mem_range_self T s)

end Curvature.Heat.Hermitian
