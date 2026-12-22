import Curvature.Connection.Equations.Conservation

/-!
# Derived quantities and spatial operators of a frame algebra

The algebraic parts of Lemmas `st:connection:wave-splitting`,
`st:connection:TA-lemma`, `st:connection:TdivM` and `st:connection:M-lemma`.
Both frame brackets act on matrices entrywise, so these identities only use
linearity of the derivations and the splitting of a frame sum into its
normal and spatial parts.
-/

open Matrix
noncomputable section

namespace Curvature.Connection.FrameAlgebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

/-- Spatial divergence of a triple. -/
def div (V : Fin 3 → B) : B := ∑ i, E.d i (V i) - ∑ l, E.β l * V l
/-- Spatial Laplacian. -/
def lap (f : B) : B := E.div fun i => E.d i f
/-- Lorentzian wave operator. -/
def box (f : B) : B := E.ddiv fun μ => E.D μ f

variable {m n : Type*}

/-- Spatial divergence of a triple of matrices. -/
def divM (V : Fin 3 → Matrix m n B) : Matrix m n B :=
  ∑ i, matD (E.d i) (V i) - ∑ l, E.β l • V l
def lapM (U : Matrix m n B) : Matrix m n B := E.divM fun i => matD (E.d i) U

theorem divM_apply (V : Fin 3 → Matrix m n B) (u : m) (v : n) :
    E.divM V u v = E.div fun i => V i u v := by
  simp only [divM, div, Matrix.sub_apply, Matrix.sum_apply, matD_apply, Matrix.smul_apply,
    smul_eq_mul]

theorem lapM_apply (U : Matrix m n B) (u : m) (v : n) : E.lapM U u v = E.lap (U u v) :=
  E.divM_apply _ u v

/-- Spatial divergence of the connection. -/
def S : Mat₄ B := E.divM fun i => E.A i.succ
def P : Mat₄ B := ∑ i, E.a i • E.A i.succ + E.S
/-- The external divergence of the connection. -/
def Q : Mat₄ B := -matD E.T (E.A 0) + E.P
/-- The contraction of the connection with itself. -/
def square : Mat₄ B := -(E.A 0 * E.A 0) + ∑ i : Fin 3, E.A i.succ * E.A i.succ
def M (i : Fin 3) : Mat₄ B := ∑ l, E.k i l • E.A l.succ
def W (μ ν : Fin 4) : Mat₄ B := ⁅E.A μ, E.A ν⁆
def H (μ ν : Fin 4) : Mat₄ B := E.F μ ν - E.W μ ν

/-- Momentum component of a maximal foliation. -/
def momentum (l : Fin 3) : B :=
  ∑ i, E.d i (E.k i l) - ∑ m, E.β m * E.k m l - ∑ i, ∑ m, E.r i m l * E.k i m

theorem F_skew (μ ν : Fin 4) : E.F μ ν = -E.F ν μ := by
  have hs : ∑ l, (E.A μ l ν - E.A ν l μ) • E.A l = -∑ l, (E.A ν l μ - E.A μ l ν) • E.A l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [← neg_smul, neg_sub]
  rw [F, F, cartanForm, cartanForm, hs, lie_swap]
  abel

theorem W_skew (μ ν : Fin 4) : E.W μ ν = -E.W ν μ := lie_swap _ _

theorem H_skew (μ ν : Fin 4) : E.H μ ν = -E.H ν μ := by
  rw [H, H, E.F_skew, E.W_skew]
  abel

/-- The external divergence split into normal and spatial parts. -/
theorem ddiv_split (w : Fin 4 → B) :
    E.ddiv w = -E.T (w 0) + (E.div fun i => w i.succ) + ∑ i, E.a i * w i.succ := by
  have h1 : ∑ l, E.A 0 l 0 * w l = ∑ i, E.a i * w i.succ := by
    rw [Fin.sum_univ_succ, E.diag, zero_mul, zero_add]
    rfl
  have h2 : ∑ i : Fin 3, ∑ l, E.A i.succ l i.succ * w l = ∑ l, E.β l * w l.succ := by
    rw [Finset.sum_comm, Fin.sum_univ_succ, ← Finset.sum_mul]
    simp only [E.entry_k', E.entry_r, Finset.sum_neg_distrib, E.k_trace, neg_zero, zero_mul,
      zero_add]
    exact Finset.sum_congr rfl fun l _ => by rw [β, Finset.sum_mul]
  rw [ddiv, Fin.sum_univ_succ]
  simp only [dOne, sign_zero, sign_succ, one_smul, neg_smul, h1, Finset.sum_sub_distrib, h2, div]
  change -(E.D 0 (w 0) - _) + (∑ i : Fin 3, E.D i.succ (w i.succ) - _) =
    -E.D 0 (w 0) + (∑ i : Fin 3, E.D i.succ (w i.succ) - _) + _
  ring

theorem box_split (f : B) :
    E.box f = -E.T (E.T f) + E.lap f + ∑ i, E.a i * E.d i f := E.ddiv_split _

/-- The Cartan identity for one normal and one spatial direction. -/
theorem TA (i : Fin 3) :
    matD E.T (E.A i.succ) = matD (E.d i) (E.A 0) + E.F 0 i.succ + E.a i • E.A 0 +
      ∑ l, E.R i l • E.A l.succ - ⁅E.A 0, E.A i.succ⁆ := by
  have h : ∑ l, (E.A 0 l i.succ - E.A i.succ l 0) • E.A l =
      E.a i • E.A 0 + ∑ l, E.R i l • E.A l.succ := by
    rw [Fin.sum_univ_succ, E.entry_0i, E.diag, sub_zero]
    refine congrArg (E.a i • E.A 0 + ·) (Finset.sum_congr rfl fun l _ => ?_)
    rw [E.entry_ij, E.entry_k, sub_neg_eq_add, add_comm, R]
  rw [F, cartanForm, h]
  change _ = matD (E.D i.succ) (E.A 0) + (matD (E.D 0) (E.A i.succ) - _ - _ + _) + _ + _ - _
  rw [T]
  abel

theorem matD_time_space (i : Fin 3) (U : Matrix m n B) :
    matD E.T (matD (E.d i) U) = matD (E.d i) (matD E.T U) + E.a i • matD E.T U +
      ∑ l, E.R i l • matD (E.d l) U := by
  ext u v
  simp only [matD_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  exact E.time_space i (U u v)

/-- Differentiating a spatial divergence along the normal. -/
theorem T_div (V : Fin 3 → B) :
    E.T (E.div V) = E.div (fun i => E.T (V i)) + ∑ i, E.a i * E.T (V i) +
      ∑ i, ∑ l, E.R i l * E.d l (V i) - ∑ l, E.T (E.β l) * V l := by
  simp only [div, map_sub, map_sum, E.time_space, der_mul, Finset.sum_add_distrib]
  ring

theorem T_divM (V : Fin 3 → Matrix m n B) :
    matD E.T (E.divM V) = E.divM (fun i => matD E.T (V i)) + ∑ i, E.a i • matD E.T (V i) +
      ∑ i, ∑ l, E.R i l • matD (E.d l) (V i) - ∑ l, E.T (E.β l) • V l := by
  ext u v
  simp only [matD_apply, E.divM_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  exact E.T_div fun i => V i u v

/-- The contraction of the second form with the spatial derivative of the
connection, once the momentum components vanish. -/
theorem M_identity (hm : ∀ l, E.momentum l = 0) :
    ∑ i, ∑ l, E.k i l • matD (E.d i) (E.A l.succ) =
      E.divM E.M - ∑ i, ∑ m, ∑ l, (E.k i m * E.r i m l) • E.A l.succ := by
  have h1 : E.divM E.M = ∑ i, ∑ l, E.k i l • matD (E.d i) (E.A l.succ) +
      ∑ l, (∑ i, E.d i (E.k i l) - ∑ m, E.β m * E.k m l) • E.A l.succ := by
    simp only [divM, M, map_sum, matD_smul, Finset.sum_add_distrib, sub_smul,
      Finset.sum_sub_distrib, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm (f := fun i l => E.d i (E.k i l) • E.A l.succ),
      Finset.sum_comm (f := fun i l => (E.β i * E.k i l) • E.A l.succ)]
    abel
  have h2 (l : Fin 3) : ∑ i, E.d i (E.k i l) - ∑ m, E.β m * E.k m l =
      ∑ i, ∑ m, E.k i m * E.r i m l := by
    have h := sub_eq_zero.mp (hm l)
    simpa only [mul_comm] using h
  rw [h1]
  simp only [h2, Finset.sum_smul]
  rw [Finset.sum_comm (f := fun l i => ∑ m, (E.k i m * E.r i m l) • E.A l.succ)]
  simp only [Finset.sum_comm (f := fun l m => (E.k _ m * E.r _ m l) • E.A l.succ)]
  abel

end Curvature.Connection.FrameAlgebra
