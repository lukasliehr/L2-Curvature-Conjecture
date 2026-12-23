import Curvature.Measure.Coarea
import Curvature.Analysis.Partition
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Finite localization at a compact set

Lemma `st:coarea:compact-localization`. The manifold may have a boundary. The second statement
exhausts an open set by the finite partitions of a sequence of compact subsets.
-/

open Set Filter Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]

/-- A smooth partition near a compact set, each member supported in a compact subset of a chart
domain inside a member of the cover. -/
theorem compact_localization {K : Set M} (hK : IsCompact K) {𝓥 : Set (Set M)}
    (ho : ∀ V ∈ 𝓥, IsOpen V) (hc : K ⊆ ⋃₀ 𝓥) :
    ∃ (N : ℕ) (ψ : Fin N → C^∞⟮I,M;𝓘(ℝ),ℝ⟯), (∀ i x, ψ i x ∈ Icc (0:ℝ) 1) ∧
      (∀ i, HasCompactSupport (ψ i) ∧ ∃ e ∈ maximalAtlas I ∞ M, ∃ V ∈ 𝓥,
        tsupport (ψ i) ⊆ e.source ∧ e.source ⊆ V) ∧
      ∃ W, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, ∑ i, ψ i x = 1 := by
  choose V hV hx using fun x : K => hc x.property
  let e (x : K) : OpenPartialHomeomorph M H := (chartAt H (x:M)).restr (V x)
  have he (x : K) : (e x).source = (chartAt H (x:M)).source ∩ V x := by
    rw [OpenPartialHomeomorph.restr_source,(ho _ (hV x)).interior_eq]
  have hK' : K ⊆ ⋃ x : K, (e x).source := fun x hxK => mem_iUnion.mpr
    ⟨⟨x,hxK⟩,(he ⟨x,hxK⟩).symm ▸ ⟨mem_chart_source H x,hx ⟨x,hxK⟩⟩⟩
  obtain ⟨N,i,ρ,-,hρ,hs,-,W,hW,hKW,h₁⟩ := finite_smooth_partition I hK (fun x : K => (e x).source)
    (fun x => (e x).open_source) hK'
  refine ⟨N,ρ,hρ,fun j => ⟨(hs j).1,e (i j),?_,V (i j),hV _,(hs j).2,?_⟩,W,hW,hKW,h₁⟩
  · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ I) (chart_mem_maximalAtlas (I := I) (n := ∞) _)
      (ho _ (hV _))
  · exact (he (i j)).le.trans inter_subset_right

/-- An open set is the increasing limit of smooth functions with compact supports inside it. -/
theorem open_exhaustion {U : Set M} (hU : IsOpen U) :
    ∃ φ : ℕ → C^∞⟮I,M;𝓘(ℝ),ℝ⟯, (∀ j x, φ j x ∈ Icc (0:ℝ) 1) ∧
      (∀ j, HasCompactSupport (φ j) ∧ tsupport (φ j) ⊆ U) ∧ (∀ x, Monotone fun j => φ j x) ∧
      ∀ x, Tendsto (fun j => φ j x) atTop (𝓝 (U.indicator (fun _ => (1:ℝ)) x)) := by
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  haveI : LocallyCompactSpace U := hU.locallyCompactSpace
  let K : CompactExhaustion U := default
  let k (j : ℕ) : Set M := Subtype.val '' K j
  have hk (j) : IsCompact (k j) := (K.isCompact j).image continuous_subtype_val
  have hkU (j) : k j ⊆ U := by rintro _ ⟨x,-,rfl⟩; exact x.property
  have hb (j : ℕ) : ∃ b : C^∞⟮I,M;𝓘(ℝ),ℝ⟯, (∀ x, b x ∈ Icc (0:ℝ) 1) ∧ HasCompactSupport b ∧
      tsupport b ⊆ U ∧ ∀ x ∈ k j, b x = 1 := by
    obtain ⟨N,-,ρ,-,hρ,hs,hl,W,-,hW,h₁⟩ := finite_smooth_partition I (hk j) (fun _ : Unit => U)
      (fun _ => hU) (fun x hx => mem_iUnion.mpr ⟨(),hkU j hx⟩)
    have hsum : ⇑(∑ i, ρ i) = fun x => ∑ i, ρ i x := by
      funext x
      exact (congrFun (map_sum (ContMDiffMap.coeFnAddMonoidHom (I := I) (N := M) (I' := 𝓘(ℝ))
        (n := ∞)
        (G := ℝ)) ρ Finset.univ) x).trans (Finset.sum_apply x _ _)
    have hsub : tsupport (fun x => ∑ i, ρ i x) ⊆ ⋃ i, tsupport (ρ i) := by
      refine closure_minimal (fun x hx => ?_)
        (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
      obtain ⟨i,-,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact mem_iUnion.mpr ⟨i,subset_tsupport _ hi⟩
    refine ⟨∑ i, ρ i,fun x => ?_,?_,?_,fun x hx => ?_⟩
    · rw [hsum]
      exact ⟨Finset.sum_nonneg fun i _ => (hρ i x).1,hl x⟩
    · rw [hsum]
      exact (isCompact_iUnion fun i => (hs i).1).of_isClosed_subset (isClosed_tsupport _) hsub
    · rw [hsum]
      exact hsub.trans (iUnion_subset fun i => (hs i).2)
    · rw [hsum]
      exact h₁ x (hW hx)
  choose b hb₀ hbc hbs hb₁ using hb
  let φ : ℕ → C^∞⟮I,M;𝓘(ℝ),ℝ⟯ := fun j => Nat.rec (b 0) (fun j f => f + b (j+1) - f * b (j+1)) j
  have hz (x : M) : φ 0 x = b 0 x := rfl
  have hstep (j : ℕ) (x : M) : φ (j+1) x = φ j x + b (j+1) x * (1 - φ j x) := by
    change φ j x + b (j+1) x - φ j x * b (j+1) x = _
    ring
  have h₀ (j : ℕ) (x : M) : φ j x ∈ Icc (0:ℝ) 1 := by
    induction j with
    | zero => exact hb₀ 0 x
    | succ j ih =>
      rw [hstep]
      have h := hb₀ (j+1) x
      constructor
      · nlinarith [ih.1,ih.2,h.1,h.2]
      · nlinarith [ih.1,ih.2,h.1,h.2]
  have hm (j : ℕ) (x : M) : φ j x ≤ φ (j+1) x := by
    rw [hstep]
    nlinarith [(h₀ j x).2,(hb₀ (j+1) x).1]
  have hs (j : ℕ) : HasCompactSupport (φ j) ∧ tsupport (φ j) ⊆ U := by
    induction j with
    | zero => exact ⟨hbc 0,hbs 0⟩
    | succ j ih =>
      have hsub : tsupport (φ (j+1)) ⊆ tsupport (φ j) ∪ tsupport (b (j+1)) := by
        refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
        by_contra hn
        rw [mem_union,not_or] at hn
        refine hx ?_
        rw [hstep,image_eq_zero_of_notMem_tsupport hn.1,image_eq_zero_of_notMem_tsupport hn.2]
        ring
      exact ⟨(ih.1.isCompact.union (hbc (j+1)).isCompact).of_isClosed_subset (isClosed_tsupport _)
        hsub,hsub.trans (union_subset ih.2 (hbs _))⟩
  have h₁ (j : ℕ) (x : M) (hx : b j x = 1) : φ j x = 1 := by
    cases j with
    | zero => exact hx
    | succ j => rw [hstep,hx]; ring
  refine ⟨φ,h₀,hs,fun x => monotone_nat_of_le_succ fun j => hm j x,fun x => ?_⟩
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    obtain ⟨j,hj⟩ := K.exists_mem ⟨x,hx⟩
    refine tendsto_atTop_of_eventually_const (i₀ := j) fun l hl => h₁ l x (hb₁ l x ?_)
    exact ⟨⟨x,hx⟩,K.subset hl hj,rfl⟩
  · rw [indicator_of_notMem hx]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun l _ => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx ((hs l).2 h)

end Curvature.Coarea
