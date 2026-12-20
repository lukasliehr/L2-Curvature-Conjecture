import Curvature.Algebra.Components

/-!
# The two contracted pairs

Lemma 122.4 (`st:fd185-1:weyl-blocks`). The symmetry after averaging holds
for a general symmetric inverse metric. Only the block product uses the
Lorentz signs. Neither statement needs the cyclic identity.
-/

noncomputable section

namespace Curvature.WeylArray

/-- A skew function on spacetime pairs is determined by the six ordered pairs. -/
theorem pair_zero (f : Slot → Slot → ℝ) (skew : ∀ i j, f i j = -f j i)
    (ht : ∀ i : Spatial, f 0 i.succ = 0)
    (hs : ∀ i, f (left i) (right i) = 0) (a b : Slot) : f a b = 0 := by
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => linarith only [skew 0 0]
    | succ i => exact ht i
  | succ i =>
    cases b using Fin.cases with
    | zero => rw [skew, ht, neg_zero]
    | succ j =>
      exact spatial_pair_zero (fun k l => f k.succ l.succ) (fun k l => skew _ _) hs i j

/-- The four blocks on the six pairs determine the full array. -/
theorem table_ext {U V : Components} (hu : PairSkew U) (hv : PairSkew V)
    (htt : ∀ i j : Spatial, U 0 i.succ 0 j.succ = V 0 i.succ 0 j.succ)
    (hts : ∀ i j : Spatial, U 0 i.succ (left j) (right j) = V 0 i.succ (left j) (right j))
    (hst : ∀ i j : Spatial, U (left i) (right i) 0 j.succ = V (left i) (right i) 0 j.succ)
    (hss : ∀ i j : Spatial,
      U (left i) (right i) (left j) (right j) = V (left i) (right i) (left j) (right j)) :
    U = V := by
  have h := hu.sub hv
  funext a b c d
  apply sub_eq_zero.mp
  refine pair_zero (fun i j => (U - V) i j c d) (fun i j => h.first i j c d) ?_ ?_ a b
  · intro i
    exact pair_zero _ (h.second 0 i.succ) (fun j => sub_eq_zero.mpr (htt i j))
      (fun j => sub_eq_zero.mpr (hts i j)) c d
  · intro i
    exact pair_zero _ (h.second (left i) (right i)) (fun j => sub_eq_zero.mpr (hst i j))
      (fun j => sub_eq_zero.mpr (hss i j)) c d

/-- Sum over the six pairs with multiplicity two. -/
theorem sum_pairs (f : Slot → Slot → ℝ) (hs : ∀ a b, f a b = f b a)
    (hd : ∀ a, f a a = 0) :
    (∑ a, ∑ b, f a b) = 2 * ∑ i : Spatial, (f 0 i.succ + f (left i) (right i)) := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, hd]
  rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 2, hs 1 3]
  ring!

/-- The contracted pairs can be interchanged for any symmetric metric. -/
theorem metricB_swap {g : Matrix Slot Slot ℝ} (hg : g.IsSymm) (U V : Components)
    (a b c d : Slot) : metricB g U V c d a b = metricB g V U a b c d := by
  unfold metricB
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun q _ => ?_
  rw [hg.apply e p, hg.apply f q]
  ring

/-- **Lemma 122.4**, symmetry part. -/
theorem S_metricB_comm {g : Matrix Slot Slot ℝ} (hg : g.IsSymm) (U V : Components) :
    S (metricB g U V) = S (metricB g V U) := by
  funext a b c d
  unfold S
  rw [metricB_swap hg U V a b c d, metricB_swap hg V U a b c d, add_comm]

theorem B_swap (U V : Components) (a b c d : Slot) : B U V c d a b = B V U a b c d := by
  simpa only [metricB_lorentz] using metricB_swap lorentz_symm U V a b c d

theorem S_B_comm (U V : Components) : S (B U V) = S (B V U) := by
  simpa only [metricB_lorentz] using S_metricB_comm lorentz_symm U V

@[simp] theorem S_B_self (U : Components) : S (B U U) = B U U := by
  funext a b c d
  unfold S
  rw [B_swap U U a b c d]
  ring

theorem B_skew {U V : Components} (hu : PairSkew U) (hv : PairSkew V) :
    PairSkew (B U V) where
  first a b c d := by
    simp only [B, hu.second _ _ a b, mul_neg, neg_mul, Finset.sum_neg_distrib]
  second a b c d := by
    simp only [B, hv.second _ _ c d, mul_neg, Finset.sum_neg_distrib]

/-- Timelike pairs have negative weight and purely spatial pairs positive weight. -/
theorem B_pairs {U V : Components} (hu : PairSkew U) (hv : PairSkew V) (a b c d : Slot) :
    B U V a b c d = 2 * ∑ i : Spatial, (-U 0 i.succ a b * V 0 i.succ c d +
      U (left i) (right i) a b * V (left i) (right i) c d) := by
  unfold B
  rw [sum_pairs]
  · simp [left, right]
  · intro p q
    rw [hu.first p q, hv.first p q]
    ring
  · intro p
    rw [hu.first_diag, mul_zero, zero_mul]

/-- **Lemma 122.4**, the four contractions of the blocks. No trace condition. -/
theorem B_W {A D : Block} (ha : A.IsSymm) (hd : D.IsSymm) :
    B (W A D) (W A D) = W ((-2 : ℝ) • X A D) ((-2 : ℝ) • Y A D) := by
  have hw := W_skew A D
  apply table_ext (B_skew hw hw) (W_skew _ _)
  · intro i j
    rw [B_pairs hw hw, W_tt]
    simp only [W_tt, W_st, X, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha.apply i k, hd.apply i k]
    ring
  · intro i j
    rw [B_pairs hw hw, W_ts]
    simp only [W_tt, W_st, W_ts, W_ss, Y, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.mul_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha.apply i k, hd.apply i k]
    ring
  · intro i j
    rw [B_pairs hw hw, W_st]
    simp only [W_tt, W_st, W_ts, W_ss, Y, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.mul_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha.apply i k, hd.apply i k]
    ring
  · intro i j
    rw [B_pairs hw hw, W_ss]
    simp only [W_ts, W_ss, X, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha.apply i k, hd.apply i k]
    ring

end Curvature.WeylArray
