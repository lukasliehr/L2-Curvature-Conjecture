import Curvature.Angular.Rotations.Kernel

/-!
# Moments of the angular variable

Lemma 80.62 (`st:angular:moments`). Applying the sum of the negative
squares of the rotations to each summand of `F` gives a telescoping
difference. Its integral vanishes, fixing the normalization of every
row and column without a choice of spherical coordinates.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

variable {p q : Space → ℝ}

theorem R_R_add (hp : IsPoly p) (hq : IsPoly q) (i : Fin 3) (z : Space) :
    R i (R i (fun w => p w + q w)) z = R i (R i p) z + R i (R i q) z := by
  rw [funext (R_add hp hq i), R_add (hp.rot i) (hq.rot i)]

theorem A_add (hp : IsPoly p) (hq : IsPoly q) (z : Space) :
    A (fun w => p w + q w) z = A p z + A q z := by
  simp only [A, R_R_add hp hq, Finset.sum_add_distrib]
  ring

theorem sum_R_xSpace_sq (z w : Sphere) :
    ∑ i, R i (fun v => xSpace v w) z ^ 2 = x z w * (1 - x z w) := by
  simp only [R_xSpace, real_inner_comm (w : Space), div_pow, ← Finset.sum_div]
  rw [V_energy, norm_eq_of_mem_sphere w, real_inner_comm (z : Space)]
  unfold x xSpace
  ring

private theorem R_R_xSpace (i : Fin 3) (z w : Space) :
    R i (R i (fun v => xSpace v w)) z = ⟪V i (V i z), w⟫ / 2 := by
  have h : IsPoly (fun v => ⟪V i v, w⟫) :=
    (isPoly_inner (V i w)).neg.congr fun v => (V_skew i v w).symm
  rw [funext (fun z => R_xSpace i z w), R_div_const h]
  congr 1
  apply HasDerivAt.deriv
  simp only [V_add, V_smul, inner_add_left, real_inner_smul_left]
  simpa only [one_mul, zero_add] using! ((hasDerivAt_const (0 : ℝ) ⟪V i z, w⟫).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪V i (V i z), w⟫))

theorem sum_R_R_xSpace (z w : Space) :
    ∑ i, R i (R i (fun v => xSpace v w)) z = 1 - 2 * xSpace z w := by
  simp only [R_R_xSpace, ← Finset.sum_div, ← sum_inner, sum_V_V, real_inner_smul_left]
  unfold xSpace
  ring

/-- Differentiate one summand, with index `k` corresponding to exponent `k+1`. -/
theorem R_powerTerm (hp : IsPoly p) (k : ℕ) (i : Fin 3) (z : Space) :
    R i (fun v => p v ^ (k + 1) / ((k : ℝ) + 1)) z = p z ^ k * R i p z := by
  rw [R_div_const (hp.pow _), R_pow hp, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem R_R_powerTerm (hp : IsPoly p) (k : ℕ) (i : Fin 3) (z : Space) :
    R i (R i (fun v => p v ^ (k + 1) / ((k : ℝ) + 1))) z =
      k * p z ^ (k - 1) * R i p z ^ 2 + p z ^ k * R i (R i p) z := by
  rw [funext (R_powerTerm hp k i), R_mul (hp.pow k) (hp.rot i), R_pow hp]
  ring

theorem A_powerTerm (k : ℕ) (z w : Sphere) :
    A (fun v => xSpace v w ^ (k + 1) / ((k : ℝ) + 1)) z =
      ((k : ℝ) + 2) * x z w ^ (k + 1) - ((k : ℝ) + 1) * x z w ^ k := by
  simp only [A, R_R_powerTerm (isPoly_xSpace w), Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_R_xSpace_sq, sum_R_R_xSpace]
  unfold x
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, Nat.cast_succ, pow_succ _ (k + 1), pow_succ _ k]
    ring

/-- **Lemma 80.62** (`st:angular:moments`), the telescoping identity. -/
theorem A_F (N : ℕ) (z w : Sphere) :
    A (fun v => F N (xSpace v w)) z = J N z w - 1 := by
  induction N with
  | zero => simp [A, F, J, JSpace, R]
  | succ N ih =>
    have he (v : Space) : F (N + 1) (xSpace v w) =
        F N (xSpace v w) + xSpace v w ^ (N + 1) / ((N : ℝ) + 1) :=
      Finset.sum_range_succ _ _
    rw [funext he, A_add ((isPoly_xSpace w).F_comp N)
      (((isPoly_xSpace w).pow _).div_const _), ih, A_powerTerm]
    unfold J JSpace x
    rw [Nat.cast_succ]
    ring

/-- Column mass of the nonnegative symmetric kernel. -/
theorem integral_J (N : ℕ) (w : Sphere) : (∫ z, J N z w ∂σ) = 4 * Real.pi := by
  have h := integral_A ((isPoly_xSpace w).F_comp N)
  have hi : Integrable (fun z => J N z w) σ := (isPoly_JSpace N w).integrable
  simp only [A_F, integral_sub hi (integrable_const _), integral_const, smul_eq_mul,
    mul_one, sphere_mass] at h
  exact sub_eq_zero.mp h

/-- Row mass of the same kernel. -/
theorem integral_J_right (N : ℕ) (z : Sphere) : (∫ w, J N z w ∂σ) = 4 * Real.pi := by
  rw [show J N z = fun w => J N w z from funext (J_symm N z)]
  exact integral_J N z

/-- **Lemma 80.62** (`st:angular:moments`), including the zeroth moment. -/
theorem integral_x_pow (k : ℕ) (w : Sphere) :
    (∫ z, x z w ^ k ∂σ) = 4 * Real.pi / ((k : ℝ) + 1) := by
  apply (eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)).mpr
  rw [mul_comm, ← integral_const_mul]
  exact integral_J k w

theorem integral_x_pow_right (k : ℕ) (z : Sphere) :
    (∫ w, x z w ^ k ∂σ) = 4 * Real.pi / ((k : ℝ) + 1) := by
  simp_rw [x_comm z]
  exact integral_x_pow k z

end Curvature.Angular
