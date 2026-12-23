import Curvature.Angular.Assembled.Separation
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Contractions of a normal monomial with three arrays

Definitions for Lemma `st:fd144-1:separate`. All tensors are given by their components in one
orthonormal frame, so that a pairing of two slots is the sum over equal entries. A full metric
contraction matches the free slots of the monomial and the slots of the three arrays in pairs. The
transfer only uses that the contraction is a finite sum of products of components with fixed
complex coefficients. After the separation of the two angles the contraction is a bilinear form in
the two cap arrays, whose norm is at most the component sum of the coefficient tensor.
-/

open Set
open scoped ComplexConjugate ENNReal
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular.Assembled (NormalMonomial coefficientSize contract)

/-- A contraction of a monomial with `o` free slots and of three arrays with index sets `a`, `b`,
`c`, for example `Fin r → Fin 3` for rank `r`. It is a finite sum of products of components with
fixed coefficients. -/
structure Contraction (o : ℕ) (a b c : Type*) where
  terms : Type
  [fintype : Fintype terms]
  coeff : terms → ℂ
  slot : terms → Fin o → Fin 3
  first : terms → a
  second : terms → b
  third : terms → c

attribute [instance] Contraction.fintype

namespace Contraction

variable {o : ℕ} {a b c : Type*} (C : Contraction o a b c)

/-- The value of the contraction, complex linear in every input. -/
def value (T : (Fin o → Fin 3) → ℝ) (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b)
    (z : EuclideanSpace ℂ c) : ℂ :=
  ∑ s, C.coeff s * (T (C.slot s) : ℂ) * (x (C.first s) * y (C.second s) * z (C.third s))

/-- The sum of the moduli of the coefficients. -/
def size : ℝ := ∑ s, ‖C.coeff s‖

theorem size_nonneg : 0 ≤ C.size := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem size_enorm : ENNReal.ofReal C.size = ∑ s, ‖C.coeff s‖ₑ := by
  rw [size,ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  simp only [ofReal_norm]

theorem value_zero (T : (Fin o → Fin 3) → ℝ) (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b) :
    C.value T x y 0 = 0 := by
  simp [value]

variable [Fintype a] [Fintype b] [Fintype c]

/-- The contraction is bounded by the product of the lengths. -/
theorem value_le {T : (Fin o → Fin 3) → ℝ} {R : ℝ} (hT : ∀ J, |T J| ≤ R)
    (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b) (z : EuclideanSpace ℂ c) :
    ‖C.value T x y z‖ ≤ C.size * R * (‖x‖ * ‖y‖ * ‖z‖) := by
  rw [value,size,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₁ := PiLp.norm_apply_le x (C.first s)
  have h₂ := PiLp.norm_apply_le y (C.second s)
  have h₃ := PiLp.norm_apply_le z (C.third s)
  have h₄ := hT (C.slot s)
  have h₅ : 0 ≤ R := (abs_nonneg _).trans h₄
  gcongr

end Contraction

/-- A full metric contraction. The `o` free slots of the monomial and the `a`, `b`, `c` slots of
the three arrays are matched in `n` pairs. -/
structure FullContraction (o a b c : ℕ) where
  n : ℕ
  pair : Fin o ⊕ Fin a ⊕ Fin b ⊕ Fin c → Fin n
  two : ∀ k, (Finset.univ.filter fun s => pair s = k).card = 2

/-- In an orthonormal frame the full contraction is the sum over all entries which agree on each
pair. -/
def FullContraction.toContraction {o a b c : ℕ} (F : FullContraction o a b c) :
    Contraction o (Fin a → Fin 3) (Fin b → Fin 3) (Fin c → Fin 3) where
  terms := Fin F.n → Fin 3
  coeff _ := 1
  slot I := fun s => I (F.pair (.inl s))
  first I := fun s => I (F.pair (.inr (.inl s)))
  second I := fun s => I (F.pair (.inr (.inr (.inl s))))
  third I := fun s => I (F.pair (.inr (.inr (.inr s))))

theorem FullContraction.size_eq {o a b c : ℕ} (F : FullContraction o a b c) :
    F.toContraction.size = 3 ^ F.n := by
  change ∑ _ : Fin F.n → Fin 3, ‖(1:ℂ)‖ = 3 ^ F.n
  simp

/-- The array with the conjugate components. -/
def conjArray {a : Type*} (x : EuclideanSpace ℂ a) : EuclideanSpace ℂ a :=
  WithLp.toLp 2 fun i => conj (x i)

theorem conjArray_apply {a : Type*} (x : EuclideanSpace ℂ a) (i : a) :
    conjArray x i = conj (x i) := rfl

theorem conjArray_real {a : Type*} {x : EuclideanSpace ℂ a} (h : ∀ i, (x i).im = 0) :
    conjArray x = x := by
  ext i
  exact Complex.conj_eq_iff_im.mpr (h i)

/-- The conjugate symbol of a real symbol is the symbol itself. -/
theorem conj_real {X Θ a : Type*} {Y : X → Θ → EuclideanSpace ℂ a}
    (h : ∀ q θ i, (Y q θ i).im = 0) : (fun q θ => conjArray (Y q θ)) = Y :=
  funext fun q => funext fun θ => conjArray_real (h q θ)

theorem conjArray_norm {a : Type*} [Fintype a] (x : EuclideanSpace ℂ a) :
    ‖conjArray x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq,conjArray_apply,RCLike.norm_conj]

theorem conjArray_measurable {a : Type*} [Fintype a] :
    Measurable (conjArray : EuclideanSpace ℂ a → EuclideanSpace ℂ a) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
  exact Complex.continuous_conj.measurable.comp (by fun_prop)

/-! ### The bilinear form after the separation of the angles -/

section Form

variable {o k l : ℕ} {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (C : Contraction o a b c)

/-- The component `(I,i)` of a cap array. -/
def entry (k : ℕ) (I : Fin k → Fin 3) (i : a) :
    (PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a) →L[ℝ] ℂ :=
  ((EuclideanSpace.proj (𝕜 := ℂ) i).comp
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a) I)).restrictScalars ℝ

theorem entry_apply (I : Fin k → Fin 3) (i : a)
    (x : PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a) : entry k I i x = x I i := rfl

theorem entry_le (I : Fin k → Fin 3) (i : a)
    (x : PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a) : ‖x I i‖ₑ ≤ ‖x‖ₑ := by
  rw [enorm_le_iff_norm_le]
  exact (PiLp.norm_apply_le (x I) i).trans (PiLp.norm_apply_le x I)

/-- The bilinear form in the cap array of the first angle and the conjugate of the cap array of the
second angle, for a coefficient tensor `d` with the increments of both angles in its slots. -/
def capForm (d : (Fin o → Fin 3) → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ)
    (z : EuclideanSpace ℂ c) : (PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a) →L[ℝ]
      (PiLp 2 fun _ : Fin l → Fin 3 => EuclideanSpace ℂ b) →L[ℝ] ℂ :=
  ∑ s, ∑ I, ∑ J, (C.coeff s * z (C.third s) * (d (C.slot s) I J : ℂ)) •
    (ContinuousLinearMap.mul ℝ ℂ).bilinearComp (entry k I (C.first s))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (entry l J (C.second s)))

omit [Fintype c] in
theorem capForm_apply (d : (Fin o → Fin 3) → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ)
    (z : EuclideanSpace ℂ c) (x : PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a)
    (y : PiLp 2 fun _ : Fin l → Fin 3 => EuclideanSpace ℂ b) :
    capForm C d z x y = ∑ s, ∑ I, ∑ J, C.coeff s * z (C.third s) * (d (C.slot s) I J : ℂ) *
      (x I (C.first s) * conj (y J (C.second s))) := by
  simp only [capForm,sum_apply,smul_apply,ContinuousLinearMap.bilinearComp_apply,smul_eq_mul]
  rfl

/-- The norm of the bilinear form. -/
theorem capForm_le {X : Type*} (d : X → (Fin o → Fin 3) → (Fin k → Fin 3) → (Fin l → Fin 3) → ℝ)
    (q : X) (z : EuclideanSpace ℂ c) (x : PiLp 2 fun _ : Fin k → Fin 3 => EuclideanSpace ℂ a)
    (y : PiLp 2 fun _ : Fin l → Fin 3 => EuclideanSpace ℂ b) :
    ‖capForm C (d q) z x y‖ₑ ≤
      ENNReal.ofReal C.size * coefficientSize d * ‖z‖ₑ * (‖x‖ₑ * ‖y‖ₑ) := by
  have hz (s : C.terms) : ‖z (C.third s)‖ₑ ≤ ‖z‖ₑ := by
    rw [enorm_le_iff_norm_le]
    exact PiLp.norm_apply_le z _
  have hd (s : C.terms) : ∑ I, ∑ J, ‖d q (C.slot s) I J‖ₑ ≤ coefficientSize d :=
    (Finset.single_le_sum (f := fun S => ∑ I, ∑ J, ‖d q S I J‖ₑ) (fun _ _ => zero_le)
      (Finset.mem_univ (C.slot s))).trans (le_iSup (fun q => ∑ S, ∑ I, ∑ J, ‖d q S I J‖ₑ) q)
  rw [capForm_apply,C.size_enorm,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  calc _ ≤ ∑ I, ∑ J, ‖C.coeff s‖ₑ * ‖z‖ₑ * ‖d q (C.slot s) I J‖ₑ * (‖x‖ₑ * ‖y‖ₑ) := by
        refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun I _ =>
          (enorm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_))
        rw [enorm_mul,enorm_mul,enorm_mul,enorm_mul,RCLike.enorm_conj]
        have h : ‖((d q (C.slot s) I J : ℝ) : ℂ)‖ₑ = ‖d q (C.slot s) I J‖ₑ := by
          rw [← ofReal_norm,← ofReal_norm,Complex.norm_real]
        rw [h]
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (hz s)) le_rfl)
          (mul_le_mul' (entry_le I _ x) (entry_le J _ y))
    _ = ‖C.coeff s‖ₑ * ‖z‖ₑ * (∑ I, ∑ J, ‖d q (C.slot s) I J‖ₑ) * (‖x‖ₑ * ‖y‖ₑ) := by
        simp only [Finset.mul_sum,Finset.sum_mul]
    _ ≤ ‖C.coeff s‖ₑ * ‖z‖ₑ * coefficientSize d * (‖x‖ₑ * ‖y‖ₑ) := by
        gcongr
        exact hd s
    _ = _ := by ring

end Form

end Curvature.Aggregation.CapTransfer
