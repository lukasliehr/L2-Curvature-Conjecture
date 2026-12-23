import Curvature.Aggregation.CapPacking
import Curvature.Initial.ScalarAssembly.Partitions

/-!
# One Borel partition at every chordal radius

Lemma `st:ff208-1:caps`. For `0 < a ≤ 1` the number of points of an a-separated set is at most
`16a⁻²`, so there is one with the largest number of points. Its open balls of radius a cover the
sphere. Subtracting from each ball the preceding ones gives disjoint Borel sets, and each centre
stays in its own set. One family of these partitions is fixed for all radii by choice. No
measurability in the radius is asserted.
-/

open MeasureTheory Metric Set
noncomputable section

namespace Curvature.Preparation

open Aggregation (cap_packing)
open Angular (Space Sphere)
open Initial.ScalarAssembly (Partition Width)

/-- A finite nonempty a-separated set of directions and a Borel partition of the sphere into sets
which contain their centres and have closures in the closed chordal balls of radius a. -/
structure CapPartition (a : ℝ) where
  Z : Finset Sphere
  nonempty : Z.Nonempty
  separated : ∀ ν ∈ Z, ∀ ν' ∈ Z, ν ≠ ν' → a ≤ ‖(ν : Space) - ν'‖
  cell : Z → Set Sphere
  borel : ∀ ν, MeasurableSet (cell ν)
  disjoint : Pairwise (Function.onFun Disjoint cell)
  cover : ⋃ ν, cell ν = univ
  mem : ∀ ν : Z, ν.val ∈ cell ν
  closed : ∀ ν : Z, closure (cell ν) ⊆ {ω | ‖(ω : Space) - ν.val‖ ≤ a}

/-- An a-separated set with the largest number of points. Its open balls of radius a cover the
sphere. -/
theorem exists_maximal_separated {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : ∃ Z : Finset Sphere,
    (∀ ν ∈ Z, ∀ ν' ∈ Z, ν ≠ ν' → a ≤ ‖(ν : Space) - ν'‖) ∧ ∀ ω, ∃ ν ∈ Z, ω ∈ ball ν a := by
  classical
  let T : Set ℕ := {n | ∃ Z : Finset Sphere,
    (∀ ν ∈ Z, ∀ ν' ∈ Z, ν ≠ ν' → a ≤ ‖(ν : Space) - ν'‖) ∧ Z.card = n}
  have hb : BddAbove T := ⟨⌊16 * (a^2)⁻¹⌋₊,by
    rintro n ⟨Z,hZ,rfl⟩
    exact Nat.le_floor (cap_packing.2 a ha.1 ha.2 Z hZ).1⟩
  obtain ⟨Z,hZ,hc⟩ : sSup T ∈ T := Nat.sSup_mem ⟨0,∅,by simp,rfl⟩ hb
  refine ⟨Z,hZ,fun ω => ?_⟩
  by_contra h
  push Not at h
  have hf (ν) (hν : ν ∈ Z) : a ≤ ‖(ω : Space) - ν‖ := by
    have h₁ := h ν hν
    rwa [mem_ball,not_lt,Subtype.dist_eq,dist_eq_norm] at h₁
  have hn : ω ∉ Z := fun hω => by
    have h₁ := hf ω hω
    rw [sub_self,norm_zero] at h₁
    exact h₁.not_gt ha.1
  have h₂ : (insert ω Z).card ≤ sSup T := le_csSup hb ⟨insert ω Z,fun ν hν ν' hν' hne => ?_,rfl⟩
  · rw [Finset.card_insert_of_notMem hn,hc] at h₂
    omega
  · rcases Finset.mem_insert.mp hν with rfl|hν₁ <;> rcases Finset.mem_insert.mp hν' with rfl|hν₂
    · exact absurd rfl hne
    · exact hf ν' hν₂
    · rw [norm_sub_rev]
      exact hf ν hν₁
    · exact hZ ν hν₁ ν' hν₂ hne

theorem exists_capPartition {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : Nonempty (CapPartition a) := by
  classical
  obtain ⟨Z,hs,hc⟩ := exists_maximal_separated ha
  let e := Z.equivFin
  let P : Z → Set Sphere := fun ν => ball ν.val a \ ⋃ ν' ∈ {ν' | e ν' < e ν}, ball ν'.val a
  have hd {ν ν' : Z} (h : e ν < e ν') : Disjoint (P ν) (P ν') :=
    disjoint_left.mpr fun ω h₁ h₂ => h₂.2 (mem_iUnion₂.mpr ⟨ν,h,h₁.1⟩)
  obtain ⟨ω₀⟩ : Nonempty Sphere := (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨ν₀,h₀,-⟩ := hc ω₀
  refine ⟨⟨Z,⟨ν₀,h₀⟩,hs,P,fun ν => measurableSet_ball.diff (MeasurableSet.biUnion
    (to_countable _) fun _ _ => measurableSet_ball),fun ν ν' hne => ?_,
    eq_univ_of_forall fun ω => ?_,fun ν => ⟨mem_ball_self ha.1,fun h => ?_⟩,fun ν => ?_⟩⟩
  · rcases lt_or_gt_of_ne (e.injective.ne hne) with h | h
    · exact hd h
    · exact (hd h).symm
  · obtain ⟨ν,hν,hω⟩ := hc ω
    obtain ⟨μ,hμ,hm⟩ := (Finset.univ.filter fun ν : Z => ω ∈ ball ν.val a).exists_min_image e
      ⟨⟨ν,hν⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hω⟩⟩
    refine mem_iUnion.mpr ⟨μ,(Finset.mem_filter.mp hμ).2,fun h => ?_⟩
    obtain ⟨κ,hκ,h₁⟩ := mem_iUnion₂.mp h
    exact (hm κ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩)).not_gt hκ
  · obtain ⟨μ,hμ,h₁⟩ := mem_iUnion₂.mp h
    have hne : ν.val ≠ μ.val := fun h₂ => by
      obtain rfl : ν = μ := Subtype.ext h₂
      exact lt_irrefl (e ν) hμ
    have h₂ := hs ν.val ν.property μ.val μ.property hne
    rw [mem_ball,Subtype.dist_eq,dist_eq_norm] at h₁
    exact h₁.not_ge h₂
  · refine (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall).trans
      fun ω hω => ?_
    rwa [mem_closedBall,Subtype.dist_eq,dist_eq_norm] at hω

/-- One family of partitions for all radii in `(0,1]`. -/
def capPartition (a : Width) : CapPartition a.val := (exists_capPartition a.property).some

namespace CapPartition

variable {a : ℝ} (P : CapPartition a)

/-- The indicators of the parts sum to one everywhere. -/
theorem sum_indicator (ω : Sphere) : ∑ ν, (P.cell ν).indicator (fun _ => (1:ℝ)) ω = 1 := by
  obtain ⟨ν,hν⟩ := mem_iUnion.mp (P.cover.ge (mem_univ ω))
  rw [Finset.sum_eq_single ν (fun μ _ h => indicator_of_notMem
    (disjoint_left.mp (P.disjoint h.symm) hν) _) (fun h => absurd (Finset.mem_univ ν) h),
    indicator_of_mem hν]

/-- The closed support of each indicator lies in the closed ball about the centre. -/
theorem tsupport_indicator (ν : P.Z) :
    tsupport ((P.cell ν).indicator fun _ => (1:ℝ)) ⊆ {ω | ‖(ω : Space) - ν.val‖ ≤ a} :=
  (closure_mono support_indicator_subset).trans (P.closed ν)

/-- The indicators are Borel weights with supports in the balls of any radius `r ≥ a`. -/
def toPartition {r : ℝ} (h : a ≤ r) : Partition (fun ν : P.Z => ν.val) r where
  weight ν := (P.cell ν).indicator fun _ => 1
  borel ν := measurable_const.indicator (P.borel ν)
  nonneg ν ω := indicator_nonneg (fun _ _ => zero_le_one) ω
  unity := P.sum_indicator
  support ν := (P.tsupport_indicator ν).trans fun ω hω => by
    change dist ω ν.val ≤ r
    rw [Subtype.dist_eq,dist_eq_norm]
    exact le_trans hω h

end CapPartition

/-- **Lemma** `st:ff208-1:caps`. For all real `0 < a ≤ 1` finite nonempty a-separated sets `Z_a` and
Borel partitions `(P_{a,ν})` of the sphere can be fixed, with `ν ∈ P_{a,ν}` and with the closure of
`P_{a,ν}` in the closed ball of radius a about ν. The indicators sum to one everywhere and their
closed supports lie in these balls. -/
theorem cap_partitions : ∃ (Z : Width → Finset Sphere) (P : ∀ a : Width, Z a → Set Sphere),
    ∀ a : Width,
      ((Z a).Nonempty ∧ ∀ ν ∈ Z a, ∀ ν' ∈ Z a, ν ≠ ν' → a.val ≤ ‖(ν : Space) - ν'‖) ∧
      ((∀ ν, MeasurableSet (P a ν)) ∧ Pairwise (Function.onFun Disjoint (P a)) ∧
        ⋃ ν, P a ν = univ) ∧
      (∀ ν : Z a, ν.val ∈ P a ν ∧ closure (P a ν) ⊆ {ω | ‖(ω : Space) - ν.val‖ ≤ a.val}) ∧
      (∀ ω, ∑ ν, (P a ν).indicator (fun _ => (1:ℝ)) ω = 1) ∧
      ∀ ν : Z a, tsupport ((P a ν).indicator fun _ => (1:ℝ)) ⊆
        {ω | ‖(ω : Space) - ν.val‖ ≤ a.val} :=
  ⟨fun a => (capPartition a).Z,fun a => (capPartition a).cell,fun a =>
    ⟨⟨(capPartition a).nonempty,(capPartition a).separated⟩,
      ⟨(capPartition a).borel,(capPartition a).disjoint,(capPartition a).cover⟩,
      fun ν => ⟨(capPartition a).mem ν,(capPartition a).closed ν⟩,(capPartition a).sum_indicator,
      (capPartition a).tsupport_indicator⟩⟩

end Curvature.Preparation
