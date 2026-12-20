import Curvature.Algebra.ThreeDimensional
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Four-dimensional curvature contractions

Remark 122.2 (`st:fd185-1:background`) and Definition 122.3
(`st:fd185-1:components`). No symmetry of the input arrays is implicit.
The general metric operations are written with all four summation indices.
We identify their orthonormal specializations with signed double sums.
-/

noncomputable section

namespace Curvature

abbrev Slot := Fin 4

abbrev Components := FourArray Slot

abbrev ThreeArray (ι : Type*) := ι → ι → ι → ℝ

namespace WeylArray

/-! ## Finite algebra (122.2) -/

theorem matrix_product {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (D : Matrix β γ ℝ) (i : α) (j : γ) :
    (A * D) i j = ∑ k, A i k * D k j := Matrix.mul_apply

theorem trace_entries {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    A.trace = ∑ i, A i i := rfl

theorem sum_exchange {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    (∑ i, ∑ j, f i j) = ∑ j, ∑ i, f i j := Finset.sum_comm

theorem sum_slots (f : Slot → ℝ) : ∑ i, f i = f 0 + ∑ i : Spatial, f i.succ :=
  Fin.sum_univ_succ f

/-- Equality on basis tuples suffices in any finite arity, including two and four. -/
theorem basis_multilinear_ext {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} (e : Module.Basis ι ℝ V)
    {f g : MultilinearMap ℝ (fun _ : Fin k => V) ℝ}
    (h : ∀ v : Fin k → ι, f (fun i => e (v i)) = g (fun i => e (v i))) :
    f = g := Module.Basis.ext_multilinear (fun _ => e) h

/-! ## Contractions (122.3) -/

def metricB (g : Matrix Slot Slot ℝ) (U V : Components) : Components :=
  fun a b c d => ∑ p, ∑ q, ∑ e, ∑ f, g p e * g q f * U p q a b * V e f c d

def metricM (g : Matrix Slot Slot ℝ) (U V : Components) : Components :=
  fun a b c d => ∑ p, ∑ q, ∑ e, ∑ l, g p e * g l q * U p a c q * V e b l d

def metricP (g : Matrix Slot Slot ℝ) (U V : Components) : Components :=
  fun a b c d => -metricB g U V a b c d + 2 * (metricM g U V a b c d - metricM g U V a b d c)

def metricSymP (g : Matrix Slot Slot ℝ) (U V : Components) : Components :=
  fun a b c d => (metricP g U V a b c d + metricP g V U a b c d) / 2

/-- Lorentz signs in an adapted orthonormal frame. -/
def sign (a : Slot) : ℝ := if a = 0 then -1 else 1

@[simp] theorem sign_zero : sign 0 = -1 := rfl

@[simp] theorem sign_succ (i : Spatial) : sign i.succ = 1 :=
  if_neg (Fin.succ_ne_zero i)

@[simp] theorem sign_sq (a : Slot) : sign a ^ 2 = 1 := by
  unfold sign
  split <;> ring

def lorentz : Matrix Slot Slot ℝ := Matrix.diagonal sign

theorem lorentz_symm : lorentz.IsSymm := Matrix.isSymm_diagonal _

def B (U V : Components) : Components :=
  fun a b c d => ∑ p, ∑ q, sign p * sign q * U p q a b * V p q c d

def M (U V : Components) : Components :=
  fun a b c d => ∑ p, ∑ q, sign p * sign q * U p a c q * V p b q d

def P (U V : Components) : Components :=
  fun a b c d => -B U V a b c d + 2 * (M U V a b c d - M U V a b d c)

def symP (U V : Components) : Components :=
  fun a b c d => (P U V a b c d + P V U a b c d) / 2

@[simp] theorem metricB_lorentz (U V : Components) : metricB lorentz U V = B U V := by
  funext a b c d
  simp [metricB, lorentz, Matrix.diagonal_apply, mul_ite, ite_mul, B]

@[simp] theorem metricM_lorentz (U V : Components) : metricM lorentz U V = M U V := by
  funext a b c d
  simp [metricM, lorentz, Matrix.diagonal_apply, mul_ite, ite_mul, M]

@[simp] theorem metricP_lorentz (U V : Components) : metricP lorentz U V = P U V := by
  funext a b c d
  simp only [metricP, metricB_lorentz, metricM_lorentz, P]

@[simp] theorem metricSymP_lorentz (U V : Components) :
    metricSymP lorentz U V = symP U V := by
  funext a b c d
  simp only [metricSymP, metricP_lorentz, symP]

/-- The signed Ricci trace at the pair of free indices. -/
def ricci (U : Components) (b d : Slot) : ℝ := ∑ a, sign a * U a b a d

/-- The Weyl assumptions are hypotheses on four-arrays. -/
structure IsWeyl (U : Components) : Prop extends PairSymm U where
  cyclic : ∀ a b c d, U a b c d + U a c d b + U a d b c = 0
  trace : ∀ b d, ricci U b d = 0

/-- The complementary pair in the spacetime index type. -/
def left (i : Spatial) : Slot := (barL i).succ
def right (i : Spatial) : Slot := (barR i).succ

/-- The spatial permutation sign. -/
def epsilon (i j k : Spatial) : ℝ :=
  if j = barL i ∧ k = barR i then 1 else if j = barR i ∧ k = barL i then -1 else 0

def E (U : Components) : Block := Matrix.of fun i j => U 0 i.succ 0 j.succ

def H (U : Components) : Block := Matrix.of fun i j => U 0 i.succ (left j) (right j)

def S (U : Components) : Components :=
  fun a b c d => (U a b c d + U c d a b) / 2

/-- The skew matrix with entries `f i` on time pairs and `g i` on complementary
pairs, in the order `01,02,03,23,31,12`. -/
def skewPair (f g : Spatial → ℝ) : Matrix Slot Slot ℝ :=
  !![0,    f 0,  f 1,  f 2;
    -f 0,  0,    g 2, -g 1;
    -f 1, -g 2,  0,    g 0;
    -f 2,  g 1, -g 0,  0]

/-- The signed extension of the block table `[A D; D (-A)]`. -/
def W (A D : Block) : Components := fun a b c d =>
  skewPair (fun i => skewPair (A i) (D i) c d)
    (fun i => skewPair (D i) (fun j => -A i j) c d) a b

def traceFree (A : Block) : Block := A - (A.trace / 3) • (1 : Block)

def project (U : Components) : Components := W (traceFree (E (S U))) (traceFree (H (S U)))

/-- The two quadratic blocks in Lemmas 122.4 and 122.5. -/
def X (A D : Block) : Block := A * A - D * D

def Y (A D : Block) : Block := A * D + D * A

/-! ## The ordered-pair table -/

@[simp] theorem skewPair_time (f g : Spatial → ℝ) (i : Spatial) :
    skewPair f g 0 i.succ = f i := by
  fin_cases i <;> rfl

@[simp] theorem skewPair_space (f g : Spatial → ℝ) (i : Spatial) :
    skewPair f g (left i) (right i) = g i := by
  fin_cases i <;> rfl

theorem skewPair_swap (f g : Spatial → ℝ) (a b : Slot) :
    skewPair f g a b = -skewPair f g b a := by
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact (neg_zero : -(0 : ℝ) = 0).symm | exact (neg_neg _).symm

theorem skewPair_neg (f g : Spatial → ℝ) (a b : Slot) :
    skewPair (fun i => -f i) (fun i => -g i) a b = -skewPair f g a b := by
  fin_cases a <;> fin_cases b <;> first | rfl | exact (neg_zero : -(0 : ℝ) = 0).symm

theorem W_skew (A D : Block) : PairSkew (W A D) where
  first a b c d := skewPair_swap _ _ a b
  second a b c d := by
    unfold W
    simp_rw [skewPair_swap _ _ c d]
    exact skewPair_neg _ _ a b

@[simp] theorem W_tt (A D : Block) (i j : Spatial) :
    W A D 0 i.succ 0 j.succ = A i j := by simp [W]

@[simp] theorem W_ts (A D : Block) (i j : Spatial) :
    W A D 0 i.succ (left j) (right j) = D i j := by simp [W]

@[simp] theorem W_st (A D : Block) (i j : Spatial) :
    W A D (left i) (right i) 0 j.succ = D i j := by simp [W]

@[simp] theorem W_ss (A D : Block) (i j : Spatial) :
    W A D (left i) (right i) (left j) (right j) = -A i j := by simp [W]

@[simp] theorem E_W (A D : Block) : E (W A D) = A := Matrix.ext (W_tt A D)

@[simp] theorem H_W (A D : Block) : H (W A D) = D := Matrix.ext (W_ts A D)

/-! ## Observer lengths and evaluations -/

def lengthSq (U : Components) : ℝ := ∑ a, ∑ b, ∑ c, ∑ d, U a b c d ^ 2

def lengthSq₃ (C : ThreeArray Slot) : ℝ := ∑ a, ∑ b, ∑ c, C a b c ^ 2

def observerNorm (U : Components) : ℝ := Real.sqrt (lengthSq U)

def observerNorm₃ (C : ThreeArray Slot) : ℝ := Real.sqrt (lengthSq₃ C)

def vector (a : Slot) (i : Slot) : ℝ := if a = i then 1 else 0

def evaluate (U : Components) (x y z w : Slot → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, x a * y b * z c * w d * U a b c d

def insertFirst (U : Components) (x : Slot → ℝ) : ThreeArray Slot :=
  fun b c d => ∑ a, x a * U a b c d

def sharp (x : Slot → ℝ) (a : Slot) : ℝ := sign a * x a

def wedge (x : Slot → ℝ) (C : ThreeArray Slot) : Components :=
  fun p q a b => x p * C q a b - x q * C p a b

theorem evaluate_vectors (U : Components) (x : Slot → ℝ) (b c d : Slot) :
    evaluate U x (vector b) (vector c) (vector d) = insertFirst U x b c d := by
  simp [evaluate, vector, insertFirst, mul_ite, ite_mul]

end WeylArray

end Curvature
