import Curvature.DivCurl.Components.Norm

/-!
# Counting the normal slots in the ambient curvature

`st:weighted-divcurl:components` (3). The four positions of a single normal
and the four nonzero positions of two normals are counted on the full array.
No field equation or trace-free assumption is used in this count.
-/

noncomputable section

namespace Curvature.DivCurl

def spatialBlock (R : Components) : FourArray Spatial :=
  fun i j p l ↦ R i.succ j.succ p.succ l.succ

def codazziBlock (R : Components) : ThreeArray Spatial :=
  fun i j l ↦ -R i.succ j.succ l.succ 0

private theorem split_pair (P : Slot → Slot → ℝ) (hz : P 0 0 = 0)
    (hs : ∀ i, P i 0 = P 0 i) :
    (∑ i, ∑ j, P i j) =
      2 * (∑ j : Spatial, P 0 j.succ) + ∑ i : Spatial, ∑ j : Spatial, P i.succ j.succ := by
  rw [WeylArray.sum_slots, WeylArray.sum_slots, hz, zero_add]
  simp_rw [WeylArray.sum_slots, hs, Finset.sum_add_distrib]
  ring

private theorem split_last (R : Components) (hR : PairSymm R) (a b : Slot) :
    (∑ p, ∑ l, R a b p l ^ 2) =
      2 * (∑ l : Spatial, R a b 0 l.succ ^ 2) +
      ∑ p : Spatial, ∑ l : Spatial, R a b p.succ l.succ ^ 2 := by
  apply split_pair (fun p l ↦ R a b p l ^ 2)
  · rw [hR.second_diag, zero_pow (by decide : 2 ≠ 0)]
  · intro l
    rw [hR.second, neg_sq]

private theorem split_first (R : Components) (hR : PairSymm R) :
    (∑ a, ∑ b, ∑ p, ∑ l, R a b p l ^ 2) =
      2 * (∑ j : Spatial, ∑ p, ∑ l, R 0 j.succ p l ^ 2) +
      ∑ i : Spatial, ∑ j : Spatial, ∑ p, ∑ l, R i.succ j.succ p l ^ 2 := by
  apply split_pair (fun a b ↦ ∑ p, ∑ l, R a b p l ^ 2)
  · simp [hR.first_diag]
  · intro i
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [hR.first, neg_sq]

private theorem one_normal_first (R : Components) (hR : PairSymm R) :
    (∑ j : Spatial, ∑ p : Spatial, ∑ l : Spatial, R 0 j.succ p.succ l.succ ^ 2) =
      threeNorm (codazziBlock R) ^ 2 := by
  rw [threeNorm_sq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [hR.exchange, hR.second, codazziBlock]

private theorem one_normal_last (R : Components) (hR : PairSymm R) :
    (∑ i : Spatial, ∑ j : Spatial, ∑ l : Spatial, R i.succ j.succ 0 l.succ ^ 2) =
      threeNorm (codazziBlock R) ^ 2 := by
  rw [threeNorm_sq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun l _ ↦ by rw [hR.second, codazziBlock]

/-- The full observer norm in the time-first adapted frame. -/
theorem spacetimeNorm_split (R : Components) (hR : PairSymm R) :
    spacetimeNorm R ^ 2 =
      4 * blockNorm (WeylArray.E R) ^ 2 + 4 * threeNorm (codazziBlock R) ^ 2 +
      spatialNorm (spatialBlock R) ^ 2 := by
  rw [spacetimeNorm_sq, split_first R hR, blockNorm_sq, spatialNorm_sq]
  simp only [split_last R hR, Finset.sum_add_distrib, ← Finset.mul_sum,
    one_normal_first R hR, one_normal_last R hR, spatialBlock, WeylArray.E, Matrix.of_apply]
  ring

theorem spacetimeNorm_decomposition (R : Components) (E : Block) (C : ThreeArray Spatial)
    (hR : PairSymm R) (hE : ∀ i j : Spatial, R 0 i.succ 0 j.succ = E i j)
    (hC : ∀ i j l : Spatial, R i.succ j.succ l.succ 0 = -C i j l) :
    spacetimeNorm R ^ 2 =
      4 * blockNorm E ^ 2 + 4 * threeNorm C ^ 2 + spatialNorm (spatialBlock R) ^ 2 := by
  have he : WeylArray.E R = E := Matrix.ext hE
  have hc : codazziBlock R = C := by
    funext i j l
    rw [codazziBlock, hC, neg_neg]
  rw [spacetimeNorm_split R hR, he, hc]

theorem electric_bound (R : Components) (hR : PairSymm R) :
    2 * blockNorm (WeylArray.E R) ≤ spacetimeNorm R := by
  apply le_of_sq_le_sq _ (spacetimeNorm_nonneg R)
  rw [spacetimeNorm_split R hR, mul_pow]
  nlinarith [sq_nonneg (threeNorm (codazziBlock R)), sq_nonneg (spatialNorm (spatialBlock R))]

theorem codazzi_bound (R : Components) (hR : PairSymm R) :
    2 * threeNorm (codazziBlock R) ≤ spacetimeNorm R := by
  apply le_of_sq_le_sq _ (spacetimeNorm_nonneg R)
  rw [spacetimeNorm_split R hR, mul_pow]
  nlinarith [sq_nonneg (blockNorm (WeylArray.E R)), sq_nonneg (spatialNorm (spatialBlock R))]

/-- The precise pointwise estimate needed in `lem:divcurl:spacetime`. -/
theorem ricci_bound (R : Components) (Ric k : Block) (hR : PairSymm R)
    (hE : ∀ i j : Spatial, R 0 i.succ 0 j.succ = Ric i j - (k * k) i j) :
    blockNorm Ric ≤ spacetimeNorm R / 2 + blockNorm k ^ 2 := by
  have he : WeylArray.E R = Ric - k * k := Matrix.ext hE
  have hd : Ric = WeylArray.E R + k * k := by rw [he, sub_add_cancel]
  rw [hd]
  exact (blockNorm_add _ _).trans (add_le_add
    (by linarith only [electric_bound R hR]) (blockNorm_square k))

end Curvature.DivCurl
