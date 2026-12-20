import Curvature.Algebra.Blocks

/-!
# The signed trace of the curvature polynomial

Step 2 of Lemma 122.6 (`st:cartan-wave:factor-three`). We keep the metric
signs inside the sums through all permutations. The direct term vanishes
by a Ricci trace. In the crossed term, adding the two equivalent orders
of the last two summation indices makes the cyclic identity applicable.
-/

noncomputable section

namespace Curvature.WeylArray

variable {U : Components}

theorem M_first (h : PairSkew U) (a b c d : Slot) : M U U b a c d = M U U a b d c := by
  unfold M
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [h.second p b c q, h.second p a d q]
  ring

theorem M_swap (h : PairSymm U) (a b c d : Slot) : M U U c d a b = M U U a b c d := by
  unfold M
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [h.exchange q c a p, h.toPairSkew.reverse a p q c, h.exchange q d p b]
  ring

theorem P_symm (h : PairSymm U) : PairSymm (P U U) where
  first a b c d := by
    unfold P
    rw [(B_skew h.toPairSkew h.toPairSkew).first a b c d,
      M_first h.toPairSkew b a c d, M_first h.toPairSkew b a d c]
    ring
  second a b c d := by
    unfold P
    rw [(B_skew h.toPairSkew h.toPairSkew).second a b c d]
    ring
  exchange a b c d := by
    unfold P
    rw [B_swap U U c d a b, M_swap h c d a b, M_swap h d c a b, M_first h.toPairSkew c d a b]

/-- Metric coefficient for the three summed indices of a trace. -/
def weight (i j k : Slot) : ℝ := sign i * sign j * sign k

/-- Trace of `M` with its two final slots reversed. -/
def crossed (U : Components) (b d : Slot) : ℝ := ∑ a, sign a * M U U a b d a

theorem ricci_B (h : PairSymm U) (b d : Slot) :
    ricci (B U U) b d = ∑ i, ∑ j, ∑ k, weight i j k * U i b j k * U i d j k := by
  simp only [ricci, B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [h.exchange j k i b, h.exchange j k i d, weight]
  ring

theorem ricci_M (h : PairSkew U) (ht : ∀ b d, ricci U b d = 0) (b d : Slot) :
    ricci (M U U) b d = 0 := by
  simp only [ricci, M, Finset.mul_sum]
  rw [← Finset.sum_comm_cycle]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  calc
    _ = -(sign i * sign j * ricci U i j * U i b j d) := by
      simp only [ricci, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h.first i k k j]
      ring
    _ = 0 := by rw [ht, mul_zero, zero_mul, neg_zero]

theorem crossed_eq (h : PairSymm U) (b d : Slot) :
    crossed U b d = ∑ i, ∑ j, ∑ k, weight i j k * U i b j k * U j d k i := by
  simp only [crossed, M, Finset.mul_sum]
  rw [← Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [h.exchange i k d j, h.toPairSkew.reverse d j i k, weight]
  ring

theorem crossed_eq_swap (h : PairSymm U) (b d : Slot) :
    crossed U b d = ∑ i, ∑ j, ∑ k, weight i j k * U i b j k * U k d i j := by
  rw [crossed_eq h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [h.second i b k j, h.second k d j i]
  unfold weight
  ring

theorem trace_cancellation (h : IsWeyl U) (b d : Slot) :
    ricci (B U U) b d + crossed U b d + crossed U b d = 0 := by
  rw [ricci_B h.toPairSymm]
  nth_rw 1 [crossed_eq h.toPairSymm]
  rw [crossed_eq_swap h.toPairSymm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun k _ => ?_
  have cyc := h.cyclic d i j k
  rw [h.first d i, h.first d j, h.first d k] at cyc
  have zero : U i d j k + U j d k i + U k d i j = 0 := by linarith only [cyc]
  rw [← mul_add, ← mul_add, zero, mul_zero]

/-- No cyclic condition is imposed on the output of the polynomial. -/
theorem ricci_P (h : IsWeyl U) (b d : Slot) : ricci (P U U) b d = 0 := by
  calc
    _ = -ricci (B U U) b d + 2 * (ricci (M U U) b d - crossed U b d) := by
      simp only [ricci, crossed, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold P
      ring
    _ = 0 := by
      rw [ricci_M h.toPairSkew h.trace]
      linarith only [trace_cancellation h b d]

end Curvature.WeylArray
