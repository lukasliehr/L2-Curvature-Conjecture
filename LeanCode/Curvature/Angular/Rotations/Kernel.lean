import Curvature.Angular.Rotations

/-!
# The polynomial kernels on the sphere

The functions from Lemma 80.62 (`st:angular:moments`) extend to the
ambient three-space. This permits rotation of either slot before restriction.
The finite sum defining `F` starts with exponent one.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

def F (N : ℕ) (u : ℝ) : ℝ := ∑ j ∈ Finset.range N, u ^ (j + 1) / ((j : ℝ) + 1)

def JSpace (N : ℕ) (z w : Space) : ℝ := ((N : ℝ) + 1) * xSpace z w ^ N

def J (N : ℕ) (z w : Sphere) : ℝ := JSpace N z w

/-- The order of differentiation in the mixed form of Lemma 80.63. -/
def mixedDerivative (N : ℕ) (i j : Fin 3) (z w : Space) : ℝ :=
  R i (fun v => R j (fun u => F N (xSpace v u)) w) z

theorem xSpace_comm (z w : Space) : xSpace z w = xSpace w z := by
  unfold xSpace
  rw [real_inner_comm]

theorem isPoly_inner (w : Space) : IsPoly (fun z => ⟪z, w⟫) := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  exact IsPoly.sum _ (f := fun i z => z i * w i) fun i _ => (IsPoly.coord i).mul (.const _)

theorem isPoly_xSpace (w : Space) : IsPoly (fun z => xSpace z w) :=
  ((IsPoly.const 1).add (isPoly_inner w)).div_const 2

theorem isPoly_xSpace_right (z : Space) : IsPoly (xSpace z) :=
  (isPoly_xSpace z).congr fun w => xSpace_comm w z

theorem IsPoly.F_comp {p : Space → ℝ} (hp : IsPoly p) (N : ℕ) :
    IsPoly (fun z => F N (p z)) :=
  IsPoly.sum (Finset.range N) (f := fun j z => p z ^ (j + 1) / ((j : ℝ) + 1))
    fun _ _ => (hp.pow _).div_const _

theorem isPoly_JSpace (N : ℕ) (w : Space) : IsPoly (fun z => JSpace N z w) :=
  (IsPoly.const _).mul ((isPoly_xSpace w).pow _)

theorem isPoly_JSpace_right (N : ℕ) (z : Space) : IsPoly (JSpace N z) :=
  (IsPoly.const _).mul ((isPoly_xSpace_right z).pow _)

theorem J_symm (N : ℕ) (z w : Sphere) : J N z w = J N w z := by
  unfold J JSpace
  rw [xSpace_comm]

theorem J_nonneg (N : ℕ) (z w : Sphere) : 0 ≤ J N z w :=
  mul_nonneg (by positivity : 0 ≤ (N : ℝ) + 1) (pow_nonneg (x_mem z w).1 N)

theorem J_continuous (N : ℕ) : Continuous (fun p : Sphere × Sphere => J N p.1 p.2) := by
  unfold J JSpace xSpace
  fun_prop

theorem R_inner (i : Fin 3) (z w : Space) :
    R i (fun v => ⟪v, w⟫) z = ⟪V i z, w⟫ := by
  apply HasDerivAt.deriv
  simp only [inner_add_left, real_inner_smul_left]
  simpa only [one_mul, zero_add] using! ((hasDerivAt_const (0 : ℝ) ⟪z, w⟫).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪V i z, w⟫))

theorem R_xSpace (i : Fin 3) (z w : Space) :
    R i (fun v => xSpace v w) z = ⟪V i z, w⟫ / 2 := by
  unfold xSpace
  rw [R_div_const ((IsPoly.const 1).add (isPoly_inner w)), R_add (.const 1) (isPoly_inner w),
    R_const, R_inner, zero_add]

theorem R_xSpace_right (i : Fin 3) (z w : Space) :
    R i (xSpace z) w = ⟪z, V i w⟫ / 2 := by
  rw [show xSpace z = fun v => xSpace v z from funext (xSpace_comm z), R_xSpace, real_inner_comm]

theorem R_xSpace_skew (i : Fin 3) (z w : Space) :
    R i (fun v => xSpace v w) z = -R i (xSpace z) w := by
  rw [R_xSpace, R_xSpace_right, V_skew, neg_div]

theorem R_JSpace (N : ℕ) (i : Fin 3) (z w : Space) :
    R i (fun v => JSpace N v w) z = -R i (fun v => JSpace N z v) w := by
  unfold JSpace
  rw [R_mul (.const _) ((isPoly_xSpace w).pow N),
    R_mul (.const _) ((isPoly_xSpace_right z).pow N),
    R_pow (isPoly_xSpace w), R_pow (isPoly_xSpace_right z), R_xSpace_skew]
  simp

end Curvature.Angular
