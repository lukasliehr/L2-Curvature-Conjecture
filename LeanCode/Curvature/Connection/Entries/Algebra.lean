import Curvature.Connection.Connection.Forms

/-!
# Lorentz skewness and entry norms

Lemma 37.3 (`st:connection:entries`), part (a) and the norm calculation
in (c). A common word of scalar directional derivatives preserves
lowering and skewness. The direction fields can be arbitrary.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

/-- Antisymmetry after lowering the row. -/
def Skew (A : Mat) : Prop := ∀ i j, lower A i j = -lower A j i

theorem skew_iff (A : Mat) : Skew A ↔ A 0 0 = 0 ∧
    (∀ i j : Fin 3, A i.succ j.succ = -A j.succ i.succ) ∧
    (∀ i : Fin 3, A 0 i.succ = A i.succ 0) := by
  constructor
  · intro h
    refine ⟨?_,fun i j => ?_,fun i => ?_⟩
    · have h₀ := h 0 0
      simp only [lower, Matrix.of_apply, sign_zero, neg_one_mul, neg_neg] at h₀
      linarith
    · simpa only [lower, Matrix.of_apply, sign_succ, one_mul] using h i.succ j.succ
    · simpa only [lower, Matrix.of_apply, sign_succ, sign_zero, neg_one_mul,
        one_mul, neg_inj] using h 0 i.succ
  · rintro ⟨h₀,h₁,h₂⟩ i j
    induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp only [lower, Matrix.of_apply, sign_zero, sign_succ, neg_one_mul,
        one_mul, h₀, neg_zero, h₂, neg_neg]
    exact h₁ _ _

def squares (A : Mat) := ∑ i, ∑ j, A i j ^ 2
def upperSquares (A : Mat) := ∑ i, ∑ j, if i < j then A i j ^ 2 else 0

theorem squares_lower (A : Mat) : squares A = squares (lower A) := by
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [lower, Matrix.of_apply, mul_pow, sq (sign i), sign_mul, one_mul]

theorem Skew.squares_eq {A : Mat} (h : Skew A) :
    squares A = squares (lower A) ∧ squares (lower A) = 2 * upperSquares (lower A) := by
  refine ⟨squares_lower A,?_⟩
  let f (i j : Fin 4) := if i < j then lower A i j ^ 2 else 0
  have he (i j : Fin 4) : lower A i j ^ 2 = f i j + f j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [f,hij,not_lt.mpr hij.le]
    · have hx : lower A i i = 0 := by linarith only [h i i]
      simp [f,hx]
    · rw [h, neg_sq]
      simp [f,hji,not_lt.mpr hji.le]
  calc
    _ = ∑ i, ∑ j, (f i j + f j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, two_mul]
      exact congrArg (upperSquares (lower A) + ·) Finset.sum_comm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}

/-- Scalar directions act on each entry, in the indicated order. -/
def word (I : ModelWithCorners ℝ E H) :
    List (∀ p : M, TangentSpace I p) → (M → Mat) → M → Mat
  | [], U => U
  | X :: L, U => matrix (D I X) (word I L U)

theorem word_neg (L : List (∀ p : M, TangentSpace I p)) {U V : M → Mat} {i j k l : Fin 4}
    (h : ∀ p, U p i j = -V p k l) (p : M) :
    word I L U p i j = -word I L V p k l := by
  induction L generalizing p with
  | nil => exact h p
  | cons X L ih =>
    have he := funext ih
    rw [word, word, matrix, matrix, Matrix.of_apply, Matrix.of_apply, D, D, he, mvfderiv_fun_neg]
    rfl

theorem word_lower (L : List (∀ p : M, TangentSpace I p)) (U : M → Mat) (p : M) :
    lower (word I L U p) = word I L (lower ∘ U) p := by
  ext i j
  induction i using Fin.cases with
  | zero =>
    have h := word_neg L (U := lower ∘ U) (V := U) (i := 0) (j := j) (k := 0) (l := j)
      (by intro q; simp [lower]) p
    simpa [lower] using h.symm
  | succ i =>
    have he : ∀ q, word I L U q i.succ j = word I L (lower ∘ U) q i.succ j := by
      induction L with
      | nil => intro q; simp [word,lower]
      | cons X L ih =>
        intro q
        rw [word, word, matrix, matrix, Matrix.of_apply, Matrix.of_apply, funext ih]
    simpa only [lower, Matrix.of_apply, sign_succ, one_mul] using he p

theorem word_skew (L : List (∀ p : M, TangentSpace I p)) {U : M → Mat}
    (h : ∀ p, Skew (U p)) (p : M) : Skew (word I L U p) := by
  intro i j
  rw [word_lower]
  exact word_neg L (fun q => h q i j) p

namespace Setting
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

theorem skew (p : M) (X : TangentSpace I p) : Skew (C.Aform p X) := by
  intro i j
  have he : (fun q => g q (C.e j q) (C.e i q)) = fun _ => if j = i then sign j else 0 :=
    funext fun q => C.gram q j i
  have h := C.metric.pair_deriv (X := C.e j) (Y := C.e i) (C.smooth j) (C.smooth i) p X
  rw [he, mvfderiv_const, zero_apply, C.metric.symm p (C.e j p)] at h
  rw [C.lower_Aform, C.lower_Aform]
  exact eq_neg_of_add_eq_zero_left h.symm

theorem skew_entries (p : M) (X : TangentSpace I p) :
    C.Aform p X 0 0 = 0 ∧
    (∀ i j : Fin 3, C.Aform p X i.succ j.succ = -C.Aform p X j.succ i.succ) ∧
    (∀ i : Fin 3, C.Aform p X 0 i.succ = C.Aform p X i.succ 0) :=
  (skew_iff _).mp (C.skew p X)

theorem entry_norm (L : List (∀ p : M, TangentSpace I p)) (X : ∀ p : M, TangentSpace I p)
    (p : M) :
    let U := fun q => C.Aform q (X q)
    squares (word I L U p) = squares (word I L (lower ∘ U) p) ∧
      squares (word I L (lower ∘ U) p) = 2 * upperSquares (word I L (lower ∘ U) p) := by
  dsimp only
  rw [← word_lower]
  exact (word_skew L (fun q => C.skew q (X q)) p).squares_eq

end Setting
end Curvature.Connection
