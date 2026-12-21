import Curvature.Geometry.SpatialNorms
import Curvature.Geometry.Distance.Paths

/-!
# A single countable family of centers at two radii

Part 19, `st:fd189-1:separated-centers`. Use the extended length
distance throughout, including between distinct components. The
cardinality estimate is on the indices whose large balls contain a
given point. The argument works also on the empty manifold.
-/

open Filter MeasureTheory Set
open scoped ENNReal Manifold ContDiff
noncomputable section

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] {g : BilinearField 𝓘(ℝ,E) M}
    (hg : IsRiemannian 𝓘(ℝ,E) g) {b D c C : ℝ}

private theorem maximal_centers :
    ∃ Z : Set M, Z.Pairwise (fun p q => ENNReal.ofReal b ≤ hg.edist p q) ∧
      ∀ p : M, p ∉ Z → ∃ q ∈ Z, p ∈ hg.spatialBall q b := by
  let S := {Z : Set M | Z.Pairwise (fun p q => ENNReal.ofReal b ≤ hg.edist p q)}
  have H (s : Set (Set M)) (hs : s ⊆ S) (hc : IsChain (· ⊆ ·) s) :
      ∃ U ∈ S, ∀ A ∈ s, A ⊆ U := by
    refine ⟨⋃₀ s,?_,fun _ ha => subset_sUnion_of_mem ha⟩
    rintro p ⟨A,hA,hp⟩ q ⟨B,hB,hq⟩ hpq
    obtain ⟨W,hw,ha,hb⟩ := hc.directedOn A hA B hB
    exact hs hw (ha hp) (hb hq) hpq
  obtain ⟨Z,hZ,hmax⟩ := zorn_subset S H
  refine ⟨Z,hZ,fun p hp => ?_⟩
  by_contra! h
  have hins : insert p Z ∈ S := by
    refine pairwise_insert.mpr ⟨hZ,fun q hq _ => ?_⟩
    have hh := not_lt.mp (show ¬ hg.edist q p < ENNReal.ofReal b from h q hq)
    exact ⟨by rwa [hg.edist_comm],hh⟩
  exact hp (hmax hins (subset_insert _ _) (mem_insert p Z))

private theorem triangle_ball {p q z : M} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hp : z ∈ hg.spatialBall p b) (hq : z ∈ hg.spatialBall q D) :
    hg.edist p q < ENNReal.ofReal (b + D) := by
  rw [ENNReal.ofReal_add hb hD]
  apply (hg.edist_triangle p z q).trans_lt
  rw [hg.edist_comm z q]
  exact ENNReal.add_lt_add hp hq

variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem separated_centers {μ : Measure M} (hb : 0 < b) (hD : b ≤ D)
    (hc : 0 < c) (hC : 0 < C) (hl : ∀ p, ENNReal.ofReal c ≤ μ (hg.spatialBall p (b/2)))
    (hu : ∀ p, μ (hg.spatialBall p (D+b/2)) ≤ ENNReal.ofReal C) :
    ∃ Z : Set M, Countable Z ∧ Z.Pairwise (fun p q => ENNReal.ofReal b ≤ hg.edist p q) ∧
      (∀ p : M, ∃ q : Z, p ∈ hg.spatialBall q b) ∧ ∀ x : M,
        let J := {q : Z | x ∈ hg.spatialBall q D}
        J.Finite ∧ (J.ncard : ℝ) ≤ C/c := by
  classical
  have self (p : M) (r : ℝ) (hr : 0 < r) : p ∈ hg.spatialBall p r := by
    letI := hg.emetric
    change hg.edist p p < ENNReal.ofReal r
    rw [← hg.emetric_edist,edist_self]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨Z,hZ,hcover⟩ := hg.maximal_centers (b := b)
  let A (q : Z) := hg.spatialBall q (b/2)
  have hd : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hp hq
    have ht := hg.triangle_ball (half_pos hb).le (half_pos hb).le hp hq
    rw [add_halves] at ht
    exact ht.not_ge (hZ i.property j.property (fun e => hij (Subtype.ext e)))
  have hz : Countable Z := Pairwise.countable_of_isOpen_disjoint (s := A) hd
    (fun _ => hg.isOpen_spatialBall _ _) (fun q => ⟨q,self _ _ (half_pos hb)⟩)
  refine ⟨Z,hz,hZ,?_,fun x => ?_⟩
  · intro p
    by_cases hp : p ∈ Z
    · exact ⟨⟨p,hp⟩,self _ _ hb⟩
    obtain ⟨q,hq,h⟩ := hcover p hp
    exact ⟨⟨q,hq⟩,h⟩
  intro J
  have hcard (s : Finset Z) (hs : (s : Set Z) ⊆ J) : (s.card : ℝ) ≤ C/c := by
    have hsub : (⋃ i ∈ s, A i) ⊆ hg.spatialBall x (D + b/2) := by
      intro p hp
      obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp hp
      have hxi : i.val ∈ hg.spatialBall x D := by
        change hg.edist x i < _
        rw [hg.edist_comm]
        exact hs hi
      have hpi : i.val ∈ hg.spatialBall p (b/2) := by
        change hg.edist p i < _
        rw [hg.edist_comm]
        exact hp
      exact hg.triangle_ball (hb.le.trans hD) (half_pos hb).le hxi hpi
    have H : (s.card : ℝ≥0∞) * ENNReal.ofReal c ≤ ENNReal.ofReal C := by
      calc
        _ = ∑ _i ∈ s, ENNReal.ofReal c := by rw [Finset.sum_const,nsmul_eq_mul]
        _ ≤ ∑ i ∈ s, μ (A i) := Finset.sum_le_sum fun i _ => hl i
        _ = μ (⋃ i ∈ s, A i) := (measure_biUnion_finset
          (fun i _ j _ hij => hd hij) (fun _ _ => hg.measurableSet_spatialBall _ _)).symm
        _ ≤ _ := (measure_mono hsub).trans (hu x)
    apply (le_div_iff₀ hc).mpr
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hc.le,
      ENNReal.toReal_ofReal hC.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  have hfin : J.Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt (C/c)
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq hi n
    exact hn.not_ge (he ▸ hcard s hs)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact ⟨hfin,hcard hfin.toFinset hfin.coe_toFinset.subset⟩

end Curvature.IsRiemannian
