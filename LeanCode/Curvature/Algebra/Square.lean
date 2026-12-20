import Curvature.Algebra.Components

/-!
# The crossed contraction on the two time rows

Lemma 122.5 (`st:fd185-1:square`). We take the spatial indices in the cyclic
order `i, barL i, barR i`. This evaluates the two alternating symbols in the
manuscript by their two nonzero entries. The calculation of the signed
contraction uses arbitrary real blocks. Symmetry and vanishing trace enter
only when the alternating products are converted to matrix products.
-/

noncomputable section

namespace Curvature.WeylArray

private theorem cyclic_sum (i : Spatial) (f : Spatial → ℝ) :
    (∑ k, f k) = f i + f (barL i) + f (barR i) := by
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    ring
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    ring

private theorem cyclic_slots (i : Spatial) (f : Slot → ℝ) :
    (∑ p, f p) = f 0 + (f i.succ + f (barL i).succ + f (barR i).succ) := by
  rw [sum_slots, cyclic_sum i]

/-- The two signed entries of `εⱼₖₗ fₖ gₗ`. -/
private def alternating (f g : Spatial → ℝ) (j : Spatial) : ℝ :=
  f (barL j) * g (barR j) - f (barR j) * g (barL j)

/-- The four terms left in the double alternating contraction `A ⋄ D`. -/
def diamond (A D : Block) (i j : Spatial) : ℝ :=
  alternating (A (barL i)) (D (barR i)) j - alternating (A (barR i)) (D (barL i)) j

/-- Polarized cofactor formula before imposing any matrix symmetries.
The product on the right has transposed indices. -/
theorem diamond_formula (A D : Block) (i j : Spatial) :
    diamond A D i j = (A * D + D * A) j i - A.trace * D j i - D.trace * A j i +
      (A.trace * D.trace - (A * D).trace) * delta i j := by
  have cover : ∀ a b : Spatial, b = a ∨ b = barL a ∨ b = barR a := by decide
  have ll : ∀ a, barL (barL a) = barR a := by decide
  have lr : ∀ a, barL (barR a) = a := by decide
  have rl : ∀ a, barR (barL a) = a := by decide
  have rr : ∀ a, barR (barR a) = barL a := by decide
  have neL : ∀ a, a ≠ barL a := by decide
  have neR : ∀ a, a ≠ barR a := by decide
  rcases cover i j with h | h | h <;> rw [h] <;>
    simp only [diamond, alternating, trace_entries, Matrix.add_apply, Matrix.mul_apply,
      cyclic_sum i, ll, lr, rl, rr, delta, if_true, if_neg (neL i), if_neg (neR i)] <;>
    ring

theorem diamond_traceFree {A D : Block} (ha : A.IsSymm) (hd : D.IsSymm)
    (hta : A.trace = 0) (htd : D.trace = 0) (i j : Spatial) :
    diamond A D i j = (A * D + D * A) i j - (A * D).trace * delta i j := by
  have h : (A * D + D * A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      ha.eq, hd.eq, add_comm]
  rw [diamond_formula, h.apply i j, hta, htd]
  ring

/-! ## The signed contraction of two rows of the skew table -/

private theorem skew_diag (f g : Spatial → ℝ) (i : Slot) : skewPair f g i i = 0 := by
  fin_cases i <;> rfl

private theorem skew_t (f g : Spatial → ℝ) (i : Spatial) :
    skewPair f g i.succ 0 = -f i := by
  fin_cases i <;> rfl

private theorem skew_L (f g : Spatial → ℝ) (i : Spatial) :
    skewPair f g (barL i).succ i.succ = -g (barR i) := by
  fin_cases i <;> rfl

private theorem skew_R (f g : Spatial → ℝ) (i : Spatial) :
    skewPair f g (barR i).succ i.succ = g (barL i) := by
  fin_cases i <;> rfl

private theorem skew_L' (f g : Spatial → ℝ) (i : Spatial) :
    skewPair f g i.succ (barL i).succ = g (barR i) := by
  fin_cases i <;> rfl

private theorem skew_R' (f g : Spatial → ℝ) (i : Spatial) :
    skewPair f g i.succ (barR i).succ = -g (barL i) := by
  fin_cases i <;> rfl

/-- Contract a time row indexed by `m` with a complementary row indexed by `u`.
The minus in the second row comes from the lower right block of the table. -/
private def rowProduct (A D : Block) (m u : Spatial) (c d : Slot) : ℝ :=
  ∑ q, sign q * skewPair (A m) (D m) c q * skewPair (D u) (fun j => -A u j) q d

/-- In the outer sum, only `p = barL i` and `p = barR i` contribute. -/
private theorem M_rows (A D : Block) (i : Spatial) (c d : Slot) :
    M (W A D) (W A D) 0 i.succ c d =
      rowProduct A D (barL i) (barR i) c d - rowProduct A D (barR i) (barL i) c d := by
  rw [M, cyclic_slots i]
  simp only [W, skew_diag, skew_t, skew_L, skew_R, sign_succ, one_mul, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg, rowProduct]

/-- The inner `q = 0` summand vanishes in both orders of the time pair. -/
private theorem row_time (A D : Block) (m u j : Spatial) :
    rowProduct A D m u 0 j.succ - rowProduct A D m u j.succ 0 =
      alternating (A m) (A u) j - alternating (D m) (D u) j := by
  rw [rowProduct, rowProduct, cyclic_slots j, cyclic_slots j]
  simp only [skew_diag, skewPair_time, skew_t, skew_L, skew_R, skew_L', skew_R', sign_succ,
    one_mul, mul_zero, zero_mul, alternating]
  ring

/-- For a complementary pair, the time summand and the remaining spatial
summand give the two respective orders of the mixed product. -/
private theorem row_space (A D : Block) (m u j : Spatial) :
    rowProduct A D m u (left j) (right j) - rowProduct A D m u (right j) (left j) =
      alternating (A m) (D u) j + alternating (D m) (A u) j := by
  rw [rowProduct, rowProduct, cyclic_slots j, cyclic_slots j]
  simp only [left, right, skew_diag, skewPair_time, skew_t, skew_L, skew_R, skew_L', skew_R',
    sign_zero, sign_succ, one_mul, mul_zero, zero_mul, alternating]
  ring

theorem M_time_diamond (A D : Block) (i j : Spatial) :
    M (W A D) (W A D) 0 i.succ 0 j.succ - M (W A D) (W A D) 0 i.succ j.succ 0 =
      diamond A A i j - diamond D D i j := by
  rw [M_rows, M_rows, sub_sub_sub_comm, row_time, row_time, sub_sub_sub_comm]
  rfl

theorem M_space_diamond (A D : Block) (i j : Spatial) :
    M (W A D) (W A D) 0 i.succ (left j) (right j) -
      M (W A D) (W A D) 0 i.succ (right j) (left j) =
      diamond A D i j + diamond D A i j := by
  rw [M_rows, M_rows, sub_sub_sub_comm, row_space, row_space]
  unfold diamond
  ring

/-- **Lemma 122.5** (`st:fd185-1:square`), time pair `(0,j)`. -/
theorem M_time {A D : Block} (ha : A.IsSymm) (hd : D.IsSymm)
    (hta : A.trace = 0) (htd : D.trace = 0) (i j : Spatial) :
    M (W A D) (W A D) 0 i.succ 0 j.succ - M (W A D) (W A D) 0 i.succ j.succ 0 =
      2 * X A D i j - (X A D).trace * delta i j := by
  rw [M_time_diamond, diamond_traceFree ha ha hta hta, diamond_traceFree hd hd htd htd]
  simp only [X, Matrix.trace_sub, Matrix.sub_apply, Matrix.add_apply]
  ring

/-- **Lemma 122.5** (`st:fd185-1:square`), complementary pair `(k,l) = bar j`. -/
theorem M_space {A D : Block} (ha : A.IsSymm) (hd : D.IsSymm)
    (hta : A.trace = 0) (htd : D.trace = 0) (i j : Spatial) :
    M (W A D) (W A D) 0 i.succ (left j) (right j) -
      M (W A D) (W A D) 0 i.succ (right j) (left j) =
      2 * Y A D i j - (Y A D).trace * delta i j := by
  rw [M_space_diamond, diamond_traceFree ha hd hta htd, diamond_traceFree hd ha htd hta]
  simp only [Y, Matrix.trace_add, Matrix.add_apply]
  ring

end Curvature.WeylArray
