import Curvature.Algebra.Blocks
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity.Finset

/-!
# A single contracted curvature slot

Step 4 of Lemma 122.6 (`st:cartan-wave:factor-three`). We keep the inserted
vector in the first slot until after summing the contraction. The projection
estimate holds for arbitrary arrays, including inputs without pair skews.
-/

noncomputable section

namespace Curvature.WeylArray

/-! ## The wedge and the signed contraction -/

/-- Interchanging the summed indices makes the two terms in the wedge agree. -/
theorem B_wedge {V : Components} (hv : PairSkew V) (x : Slot → ℝ)
    (C : ThreeArray Slot) (a b c d : Slot) :
    B (wedge x C) V a b c d =
      2 * ∑ q, sign q * C q a b * insertFirst V (sharp x) q c d := by
  let f (p q : Slot) := sign q * C q a b * (sharp x p * V p q c d)
  have he (p q : Slot) :
      sign p * sign q * wedge x C p q a b * V p q c d = f p q + f q p := by
    dsimp [wedge, f, sharp]
    rw [hv.first q p c d]
    ring
  simp only [B, he, Finset.sum_add_distrib]
  rw [sum_exchange f, ← two_mul]
  simp only [f, ← Finset.mul_sum, insertFirst]

/-- The same identity written using the multilinear evaluation on basis vectors. -/
theorem B_wedge_evaluate {V : Components} (hv : PairSkew V) (x : Slot → ℝ)
    (C : ThreeArray Slot) (a b c d : Slot) :
    B (wedge x C) V a b c d =
      2 * ∑ q, sign q * C q a b * evaluate V (sharp x) (vector q) (vector c) (vector d) := by
  simp only [B_wedge hv, evaluate_vectors]

/-- Cauchy–Schwarz in the single remaining contraction index. -/
theorem lengthSq_B_wedge_le {V : Components} (hv : PairSkew V) (x : Slot → ℝ)
    (C : ThreeArray Slot) :
    lengthSq (B (wedge x C) V) ≤
      4 * (lengthSq₃ C * lengthSq₃ (insertFirst V (sharp x))) := by
  let T := insertFirst V (sharp x)
  have entry (a b c d : Slot) :
      B (wedge x C) V a b c d ^ 2 ≤
        4 * ((∑ q, C q a b ^ 2) * ∑ q, T q c d ^ 2) := by
    rw [B_wedge hv, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [mul_pow, sign_sq, one_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun q => sign q * C q a b) (fun q => T q c d)
  calc
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, 4 * ((∑ q, C q a b ^ 2) * ∑ q, T q c d ^ 2) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => entry a b c d
    _ = _ := by
      have reorder (R : ThreeArray Slot) :
          (∑ a, ∑ b, ∑ q, R q a b ^ 2) = lengthSq₃ R := Finset.sum_comm_cycle
      simp only [← Finset.mul_sum, ← Finset.sum_mul, reorder]
      rfl

/-! ## The four steps of the projection -/

/-- Averaging with the pair transpose is contractive in the entry norm. -/
theorem lengthSq_S_le (U : Components) : lengthSq (S U) ≤ lengthSq U := by
  have swap : (∑ a, ∑ b, ∑ c, ∑ d, U c d a b ^ 2) = lengthSq U := by
    rw [Finset.sum_comm_cycle]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm_cycle
  calc
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, (2 : ℝ)⁻¹ * (U a b c d ^ 2 + U c d a b ^ 2) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
      unfold S
      linarith only [sq_nonneg (U a b c d - U c d a b)]
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, swap]
      unfold lengthSq
      ring

/-- Squared Euclidean length of the entries of a spatial block. -/
def blockLengthSq (A : Block) : ℝ := ∑ i, ∑ j, A i j ^ 2

private theorem selected_pairs_le (f : Slot → Slot → ℝ) :
    (∑ j : Spatial, f 0 j.succ ^ 2) + (∑ j, f (left j) (right j) ^ 2) ≤
      ∑ c, ∑ d, f c d ^ 2 := by
  rw [sum_slots, sum_slots (fun d => f 0 d ^ 2)]
  refine add_le_add (le_add_of_nonneg_left (sq_nonneg _)) ?_
  calc
    _ ≤ ∑ j, ∑ d, f (left j) d ^ 2 :=
      Finset.sum_le_sum fun j _ =>
        Finset.single_le_sum (fun d _ => sq_nonneg (f (left j) d)) (Finset.mem_univ _)
    _ = _ := Equiv.sum_comp (Equiv.addRight (1 : Spatial))
      (fun j => ∑ d, f j.succ d ^ 2)

/-- The time rows in the two chosen blocks select disjoint entries. -/
theorem blockLengthSq_E_add_H_le (U : Components) :
    blockLengthSq (E U) + blockLengthSq (H U) ≤ lengthSq U := by
  unfold blockLengthSq lengthSq
  rw [← Finset.sum_add_distrib, sum_slots]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [sum_slots]
  exact le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ =>
    selected_pairs_le (U 0 i.succ))

/-- Removing the trace subtracts exactly the squared length of the scalar part. -/
theorem blockLengthSq_traceFree (A : Block) :
    blockLengthSq (traceFree A) = blockLengthSq A - A.trace ^ 2 / 3 := by
  have entry (i j : Spatial) : traceFree A i j ^ 2 = A i j ^ 2 +
      (if i = j then (A.trace / 3) ^ 2 - 2 * (A.trace / 3) * A i i else 0) := by
    simp only [traceFree, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> subst_vars <;> ring
  simp only [blockLengthSq, entry, Finset.sum_add_distrib, Fintype.sum_ite_eq,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Spatial, Fintype.card_fin, trace_entries]
  norm_num
  ring

/-- Two copies of each block, with four orientations for each pair of pairs. -/
theorem lengthSq_W (A D : Block) :
    lengthSq (W A D) = 8 * (blockLengthSq A + blockLengthSq D) := by
  have hw := W_skew A D
  have row (a b : Slot) : (∑ c, ∑ d, W A D a b c d ^ 2) =
      2 * ∑ j : Spatial, (W A D a b 0 j.succ ^ 2 + W A D a b (left j) (right j) ^ 2) := by
    apply sum_pairs
    · intro c d
      rw [hw.second a b c d, neg_sq]
    · intro c
      rw [hw.second_diag, zero_pow (by decide : 2 ≠ 0)]
  unfold lengthSq
  rw [sum_pairs]
  · simp only [row, W_tt, W_ts, W_st, W_ss, neg_sq, Finset.sum_add_distrib,
      ← Finset.mul_sum, blockLengthSq]
    ring
  · intro a b
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [hw.first a b c d, neg_sq]
  · intro a
    simp [hw.first_diag]

theorem lengthSq_project_le (U : Components) : lengthSq (project U) ≤ 8 * lengthSq U := by
  rw [project, lengthSq_W, blockLengthSq_traceFree, blockLengthSq_traceFree]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (add_le_add (sub_le_self _ (by positivity)) (sub_le_self _ (by positivity))).trans
    ((blockLengthSq_E_add_H_le (S U)).trans (lengthSq_S_le U))

theorem observerNorm_project_le (U : Components) :
    observerNorm (project U) ≤ Real.sqrt 8 * observerNorm U := by
  simpa only [observerNorm, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)] using
    Real.sqrt_le_sqrt (lengthSq_project_le U)

theorem lengthSq_smul (t : ℝ) (U : Components) :
    lengthSq (t • U) = t ^ 2 * lengthSq U := by
  simp only [lengthSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- **Lemma 122.6**, final estimate. Only the first slot of `V` receives the
raised covector. There is no symmetry assumption on the three-array `C`. -/
theorem project_wedge_bound {V : Components} (hv : PairSkew V) (x : Slot → ℝ)
    (C : ThreeArray Slot) :
    observerNorm ((-3 : ℝ) • project (B (wedge x C) V)) ≤
      12 * Real.sqrt 2 * observerNorm₃ C * observerNorm₃ (insertFirst V (sharp x)) := by
  have nonneg (R : ThreeArray Slot) : 0 ≤ lengthSq₃ R := by
    unfold lengthSq₃
    positivity
  unfold observerNorm observerNorm₃
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [lengthSq_smul]
  simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (nonneg _)]
  linarith only [lengthSq_project_le (B (wedge x C) V), lengthSq_B_wedge_le hv x C]

/-- In the adapted frame the metric and its inverse have the same diagonal. -/
def flat (v : Slot → ℝ) (p : Slot) : ℝ := ∑ q, lorentz p q * v q

@[simp] theorem sharp_flat (v : Slot → ℝ) : sharp (flat v) = v := by
  funext p
  simp only [sharp, flat, lorentz, Matrix.diagonal_apply, ite_mul, zero_mul,
    Fintype.sum_ite_eq, ← mul_assoc, ← sq, sign_sq, one_mul]

/-- In particular, lowering a generator `L` in the input wedge inserts `L` itself. -/
theorem project_wedge_flat_bound {V : Components} (hv : PairSkew V) (L : Slot → ℝ)
    (C : ThreeArray Slot) :
    observerNorm ((-3 : ℝ) • project (B (wedge (flat L) C) V)) ≤
      12 * Real.sqrt 2 * observerNorm₃ C * observerNorm₃ (insertFirst V L) := by
  simpa only [sharp_flat] using project_wedge_bound hv (flat L) C

end Curvature.WeylArray
