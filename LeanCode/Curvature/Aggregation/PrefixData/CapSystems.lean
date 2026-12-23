import Curvature.Aggregation.CapPacking
import Curvature.Aggregation.Caps

/-!
# Existence of cap systems

For field (4) of `st:zp-s147:prefix-data`. The sphere is compact, so finitely many balls of radius
`d₀/2` cover it, and the differences of these balls are macrocaps of diameter at most `d₀`. At each
scale a separated set of centres of maximal cardinality has caps that cover the sphere, and the
indicators of the differences of these caps are Borel weights with sum one.
-/

open Metric Set
open scoped Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)

/-- Differences of finitely many Borel sets that cover the sphere. -/
private theorem exists_differences {n : ℕ} (B : Fin n → Set Sphere)
    (hB : ∀ i, MeasurableSet (B i)) (h : ⋃ i, B i = univ) : ∃ Ω : Fin n → Set Sphere,
      (∀ i, MeasurableSet (Ω i)) ∧ (∀ i, Ω i ⊆ B i) ∧
        Pairwise (Function.onFun Disjoint Ω) ∧ ⋃ i, Ω i = univ := by
  refine ⟨fun i => B i \ ⋃ j ∈ Finset.univ.filter (· < i),B j,fun i => (hB i).diff
    (Finset.measurableSet_biUnion _ fun j _ => hB j),fun i => sdiff_subset,?_,?_⟩
  · have hd {i j : Fin n} (hij : i < j) : Disjoint
        (B i \ ⋃ k ∈ Finset.univ.filter (· < i),B k)
        (B j \ ⋃ k ∈ Finset.univ.filter (· < j),B k) := by
      refine Set.disjoint_left.mpr fun x hi hj => hj.2 ?_
      exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,hi.1⟩
    exact fun i j hij => (lt_or_gt_of_ne hij).elim hd fun h => (hd h).symm
  · refine eq_univ_of_forall fun x => ?_
    have hx : ∃ i, x ∈ B i := mem_iUnion.mp (h ▸ mem_univ x)
    classical
    have hs : (Finset.univ.filter fun i => x ∈ B i).Nonempty :=
      hx.imp fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    let i := (Finset.univ.filter fun i => x ∈ B i).min' hs
    refine mem_iUnion.mpr ⟨i,(Finset.mem_filter.mp (Finset.min'_mem _ hs)).2,fun hj => ?_⟩
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hj
    exact ((Finset.mem_filter.mp hj).2.trans_le
      (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxj⟩))).false

/-- For every diameter bound the sphere has a finite Borel partition into macrocaps. -/
theorem exists_macrocaps {d : ℝ} (hd : 0 < d) : ∃ n : ℕ, 1 ≤ n ∧ ∃ Ω : Fin n → Set Sphere,
    (∀ k, MeasurableSet (Ω k)) ∧ Pairwise (Function.onFun Disjoint Ω) ∧ ⋃ k, Ω k = univ ∧
      ∀ k, diam (Ω k) ≤ d := by
  obtain ⟨t,-,ht⟩ := isCompact_univ.elim_finite_subcover_image (b := (univ : Set Sphere))
    (c := fun x => ball x (d/2)) (fun x _ => isOpen_ball)
    fun x _ => mem_iUnion₂.mpr ⟨x,mem_univ _,mem_ball_self (half_pos hd)⟩
  obtain ⟨hf,ht⟩ := ht
  let s := hf.toFinset
  let e := s.equivFin
  have hc : ⋃ i, ball ((e.symm i).val) (d/2) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨y,hy,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    refine mem_iUnion.mpr ⟨e ⟨y,hf.mem_toFinset.mpr hy⟩,?_⟩
    rwa [e.symm_apply_apply]
  obtain ⟨Ω,h₁,h₂,h₃,h₄⟩ := exists_differences _ (fun _ => measurableSet_ball) hc
  refine ⟨s.card,?_,Ω,h₁,h₃,h₄,fun k => ?_⟩
  · by_contra hn
    have h₀ : s.card = 0 := by omega
    obtain ⟨x,hx⟩ := NormedSpace.sphere_nonempty (E := Space) (x := 0) (r := 1) |>.mpr zero_le_one
    obtain ⟨k,-⟩ := mem_iUnion.mp (h₄.symm ▸ mem_univ (⟨x,hx⟩ : Sphere) : _ ∈ ⋃ k, Ω k)
    exact absurd k.isLt (by omega)
  · refine (diam_mono (h₂ k) isBounded_ball).trans ((diam_ball (half_pos hd).le).trans ?_)
    linarith

/-- A cap system exists at every scale, with any given macrocaps. -/
theorem exists_capSystem (κ : CapConstants) {Ω : Fin κ.K₀ → Set Sphere}
    (h₁ : ∀ k, MeasurableSet (Ω k)) (h₂ : Pairwise (Function.onFun Disjoint Ω))
    (h₃ : ⋃ k, Ω k = univ) (h₄ : ∀ k, diam (Ω k) ≤ κ.d₀) (j : ℕ) :
    ∃ K : CapSystem κ j, K.Ω = Ω := by
  classical
  let a := κ.c₀ * κ.δ j
  have hδ := κ.δ_mem j
  have ha : 0 < a := mul_pos κ.c₀_mem.1 hδ.1
  have haδ : a ≤ κ.δ j := mul_le_of_le_one_left hδ.1.le κ.c₀_mem.2
  have ha' : a ≤ 1 := haδ.trans (hδ.2.trans (by norm_num))
  let P (E : Finset Sphere) : Prop := ∀ ν ∈ E, ∀ ν' ∈ E, ν ≠ ν' → a ≤ dist ν ν'
  have hb : BddAbove {n : ℕ | ∃ E, P E ∧ E.card = n} := by
    refine ⟨⌈16 * (a^2)⁻¹⌉₊,?_⟩
    rintro n ⟨E,hE,rfl⟩
    refine Nat.cast_le.mp (((cap_packing.2 a ha ha' E fun ν h ν' h' hne => ?_).1).trans
      (Nat.le_ceil _))
    rw [← dist_eq_norm,← Subtype.dist_eq]
    exact hE ν h ν' h' hne
  have hn : {n : ℕ | ∃ E, P E ∧ E.card = n}.Nonempty := ⟨0,∅,by simp [P],rfl⟩
  obtain ⟨Γ,hΓ,hc⟩ := Nat.sSup_mem hn hb
  have hcover (x : Sphere) : ∃ ν ∈ Γ, x ∈ closedBall ν a := by
    by_contra! hx
    have hx' (ν : Sphere) (hν : ν ∈ Γ) : a < dist x ν := not_le.mp (hx ν hν)
    have hn : x ∉ Γ := fun h => ((hx' x h).trans_eq (dist_self x)).not_gt ha
    have hP : P (insert x Γ) := by
      intro ν hν ν' hν' hne
      rcases Finset.mem_insert.mp hν with h | h <;> rcases Finset.mem_insert.mp hν' with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · exact h ▸ (hx' ν' h').le
      · exact h' ▸ dist_comm x ν ▸ (hx' ν h).le
      · exact hΓ ν h ν' h' hne
    have := le_csSup hb ⟨_,hP,rfl⟩
    rw [Finset.card_insert_of_notMem hn,← hc] at this
    omega
  let e := Γ.equivFin
  have hu : ⋃ i, closedBall ((e.symm i).val) a = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨ν,hν,hx⟩ := hcover x
    refine mem_iUnion.mpr ⟨e ⟨ν,hν⟩,?_⟩
    rwa [e.symm_apply_apply]
  obtain ⟨D,g₁,g₂,g₃,g₄⟩ := exists_differences _ (fun _ => measurableSet_closedBall) hu
  let η (ν : Sphere) (ω : Sphere) : ℝ :=
    if h : ν ∈ Γ then (D (e ⟨ν,h⟩)).indicator 1 ω else 0
  have hη {ν : Sphere} (h : ν ∈ Γ) : η ν = (D (e ⟨ν,h⟩)).indicator 1 :=
    funext fun ω => dif_pos h
  refine ⟨{ Γ := Γ
            η := η
            borel := fun ν hν => ?_
            mem := fun ν hν ω => ?_
            sum := fun ω => ?_
            support := fun ν hν => ?_
            separated := hΓ
            Ω := Ω
            Ω_borel := h₁
            Ω_disjoint := h₂
            Ω_cover := h₃
            Ω_diam := h₄ },rfl⟩
  · rw [hη hν]
    exact measurable_one.indicator (g₁ _)
  · rw [hη hν]
    by_cases h : ω ∈ D (e ⟨ν,hν⟩)
    · rw [indicator_of_mem h]
      exact ⟨zero_le_one,le_rfl⟩
    · rw [indicator_of_notMem h]
      exact ⟨le_rfl,zero_le_one⟩
  · obtain ⟨k,hk⟩ := mem_iUnion.mp (g₄.symm ▸ mem_univ ω : ω ∈ ⋃ i, D i)
    rw [Finset.sum_eq_single (e.symm k).val]
    · rw [hη (e.symm k).property,Subtype.coe_eta,e.apply_symm_apply,indicator_of_mem hk]
      rfl
    · intro ν hν hne
      rw [hη hν]
      refine indicator_of_notMem (fun h => ?_) _
      have hk' : k ≠ e ⟨ν,hν⟩ := fun h' => hne (by rw [h',e.symm_apply_apply])
      exact Set.disjoint_left.mp (g₃ hk') hk h
    · exact fun h => absurd (e.symm k).property h
  · refine closure_minimal (fun ω hω => ?_) isClosed_closedBall
    have h : ω ∈ D (e ⟨ν,hν⟩) := by
      by_contra h
      refine hω ?_
      rw [hη hν,indicator_of_notMem h]
    have h' := g₂ _ h
    rw [e.symm_apply_apply] at h'
    exact closedBall_subset_closedBall haδ h'

/-- Cap constants with prescribed `c_*,c₀,r_*,d₀` and a macrocap count for which a cap system exists
at every scale. -/
theorem exists_capConstants {c c₀ r d₀ : ℝ} (hc : c ∈ Ioc (0:ℝ) (1/8)) (hc₀ : c₀ ∈ Ioc (0:ℝ) 1)
    (hr : 1 ≤ r) (hd : d₀ ∈ Ioc (0:ℝ) (1/4)) : ∃ κ : CapConstants, κ.c = c ∧ κ.c₀ = c₀ ∧
      κ.r = r ∧ κ.d₀ = d₀ ∧ ∀ j, Nonempty (CapSystem κ j) := by
  obtain ⟨n,hn,Ω,h₁,h₂,h₃,h₄⟩ := exists_macrocaps hd.1
  let κ : CapConstants := ⟨c,c₀,r,d₀,n,hc,hc₀,hr,hd,hn⟩
  exact ⟨κ,rfl,rfl,rfl,rfl,fun j => (exists_capSystem κ h₁ h₂ h₃ h₄ j).nonempty⟩

end Curvature.Aggregation
