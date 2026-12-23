import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Rational monomials in two unit normals

Definitions for Lemma `st:a17-oriented-gram:coefficients`. For two unit vectors with scalar
product `s` the small vectors `D`, `U`, `V` are `θ` times expressions in the normalized difference
`θ⁻¹(N-N')`, and `q`, `h` are `θ²` times such expressions. The normalized expressions are defined
for all pairs of arrays. For unit arrays they differ from the monomial by a power of `θ`.
-/

noncomputable section

namespace Curvature.Angular.Assembled

/-- The vectors `D = N-N'`, `U = N-sN'`, `V = N'-sN`, `N`, `N'` and `W = N+N'`. -/
inductive PairVector
  | D | U | V | N | N' | W

/-- The scalars `s = g(N,N')`, `1+s`, `q = s-1` and `h = 1-s²`. -/
inductive PairScalar
  | s | oneAdd | q | h

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The vector formed from an ordered pair with scalar product `s`. -/
def PairVector.eval (s : ℝ) (n n' : E) : PairVector → E
  | .D => n - n'
  | .U => n - s • n'
  | .V => n' - s • n
  | .N => n
  | .N' => n'
  | .W => n + n'

/-- The scalar formed from the scalar product `s`. -/
def PairScalar.eval (s : ℝ) : PairScalar → ℝ
  | .s => s
  | .oneAdd => 1 + s
  | .q => s - 1
  | .h => 1 - s ^ 2

/-- The indicator of the small vectors `D`, `U`, `V`. -/
def PairVector.small : PairVector → ℕ
  | .D | .U | .V => 1
  | .N | .N' | .W => 0

/-- The indicator of the vectors `N`, `N'`, `W`. -/
def PairVector.large : PairVector → ℕ
  | .D | .U | .V => 0
  | .N | .N' | .W => 1

theorem PairVector.small_add_large (f : PairVector) : f.small + f.large = 1 := by cases f <;> rfl

theorem PairVector.map_eval (A : E →ₗ[ℝ] E') (s : ℝ) (n n' : E) (f : PairVector) :
    A (f.eval s n n') = f.eval s (A n) (A n') := by
  cases f <;> simp only [eval,map_sub,map_add,map_smul]

/-- The normalized half square `|M-M'|²/(2θ²)`. -/
def halfSquare (θ : ℝ) (M M' : Fin 3 → ℝ) : ℝ := (∑ i, (θ⁻¹ * (M i - M' i)) ^ 2) / 2

/-- The normalized vectors. -/
def PairVector.scaled (θ : ℝ) (M M' : Fin 3 → ℝ) (i : Fin 3) : PairVector → ℝ
  | .D => θ⁻¹ * (M i - M' i)
  | .U => θ⁻¹ * (M i - M' i) + θ * (halfSquare θ M M' * M' i)
  | .V => -1 * (θ⁻¹ * (M i - M' i)) + θ * (halfSquare θ M M' * M i)
  | .N => M i
  | .N' => M' i
  | .W => M i + M' i

/-- The normalized scalars. -/
def PairScalar.scaled (θ : ℝ) (M M' : Fin 3 → ℝ) : PairScalar → ℝ
  | .s => -1 + (2 - θ ^ 2 * halfSquare θ M M')
  | .oneAdd => 2 - θ ^ 2 * halfSquare θ M M'
  | .q => -θ ^ 2 * halfSquare θ M M'
  | .h => θ ^ 2 * halfSquare θ M M' * (2 - θ ^ 2 * halfSquare θ M M')

section Unit
variable {θ : ℝ} {M M' : Fin 3 → ℝ}

theorem halfSquare_unit (hθ : θ ≠ 0) (h : ∑ i, M i ^ 2 = 1) (h' : ∑ i, M' i ^ 2 = 1) :
    θ ^ 2 * halfSquare θ M M' = 1 - ∑ i, M i * M' i := by
  simp only [halfSquare,Fin.sum_univ_three] at *
  field_simp
  linear_combination h + h'

theorem PairVector.eval_eq (hθ : θ ≠ 0) (h : ∑ i, M i ^ 2 = 1) (h' : ∑ i, M' i ^ 2 = 1)
    (f : PairVector) (i : Fin 3) :
    f.eval (∑ i, M i * M' i) M M' i = θ ^ f.small * f.scaled θ M M' i := by
  have k := halfSquare_unit hθ h h'
  have c := mul_inv_cancel₀ hθ
  cases f <;> simp only [eval,small,scaled,pow_one,pow_zero,one_mul,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply]
  · linear_combination -(M i - M' i) * c
  · linear_combination -(M i - M' i) * c - M' i * k
  · linear_combination (M i - M' i) * c - M i * k

theorem PairScalar.eval_eq (hθ : θ ≠ 0) (h : ∑ i, M i ^ 2 = 1) (h' : ∑ i, M' i ^ 2 = 1)
    (f : PairScalar) : f.eval (∑ i, M i * M' i) = f.scaled θ M M' := by
  cases f <;> simp only [eval,scaled,neg_mul,halfSquare_unit hθ h h'] <;> ring

end Unit

/-- A monomial with `o` output slots: a product of scalars and of vectors, in which the slots of
the listed `pairs` are contracted with the metric and the vectors `slots` are kept in order,
divided by `q ^ a * h ^ b`. -/
structure NormalMonomial (o : ℕ) where
  scalars : List PairScalar
  pairs : List (PairVector × PairVector)
  slots : Fin o → PairVector
  a : ℕ
  b : ℕ

namespace NormalMonomial
variable {o : ℕ} (T : NormalMonomial o)

/-- The number `m` of factors `D`, `U`, `V`. -/
def small : ℕ := (T.pairs.map fun p => p.1.small + p.2.small).sum + ∑ i, (T.slots i).small

/-- The number `j` of the other factors in the numerator. -/
def large : ℕ := T.scalars.length + (T.pairs.map fun p => p.1.large + p.2.large).sum +
  ∑ i, (T.slots i).large

/-- The exponent `m-2a-2b` of the centre distance. -/
def power : ℤ := T.small - 2 * T.a - 2 * T.b

/-- The bound `C_K^{m+j}(8K²/3)^{a+b}(4/3)^b` with `C_K = 20(1+K)²`. -/
def bound (K : ℝ) : ℝ :=
  (20 * (1 + K) ^ 2) ^ (T.small + T.large) * (8 * K ^ 2 / 3) ^ (T.a + T.b) * (4 / 3) ^ T.b

/-- The components of the monomial for a metric `g` and components `coord` in a frame. -/
def value (g : E → E → ℝ) (coord : E → Fin 3 → ℝ) (n n' : E) (J : Fin o → Fin 3) : ℝ :=
  (T.scalars.map (PairScalar.eval (g n n'))).prod *
    (T.pairs.map fun p => g (p.1.eval (g n n') n n') (p.2.eval (g n n') n n')).prod *
    (∏ i, coord ((T.slots i).eval (g n n') n n') (J i)) /
    ((g n n' - 1) ^ T.a * (1 - g n n' ^ 2) ^ T.b)

/-- The components of the normalized monomial. -/
def scaled (θ : ℝ) (M M' : Fin 3 → ℝ) (J : Fin o → Fin 3) : ℝ :=
  (T.scalars.map fun f => f.scaled θ M M').prod *
    (T.pairs.map fun p => ∑ i, p.1.scaled θ M M' i * p.2.scaled θ M M' i).prod *
    (∏ i, (T.slots i).scaled θ M M' (J i)) *
    ((-1) ^ T.a * (halfSquare θ M M')⁻¹ ^ (T.a + T.b) *
      (2 - θ ^ 2 * halfSquare θ M M')⁻¹ ^ T.b)

theorem small_add_large :
    T.small + T.large = T.scalars.length + 2 * T.pairs.length + o := by
  have h (l : List (PairVector × PairVector)) : (l.map fun p => p.1.small + p.2.small).sum +
      (l.map fun p => p.1.large + p.2.large).sum = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have := p.1.small_add_large
      have := p.2.small_add_large
      omega
  have h' : ∑ i, (T.slots i).small + ∑ i, (T.slots i).large = o := by
    rw [← Finset.sum_add_distrib]
    simp [PairVector.small_add_large]
  have := h T.pairs
  simp only [small,large]
  omega

/-- The components are those of the arrays in an orthonormal frame. -/
theorem value_frame {g : E → E → ℝ} (A : E →ₗ[ℝ] Fin 3 → ℝ)
    (hg : ∀ u v, g u v = ∑ i, A u i * A v i) (n n' : E) (J : Fin o → Fin 3) :
    T.value g (fun u => A u) n n' J =
      T.value (fun u v => ∑ i, u i * v i) (fun u => u) (A n) (A n') J := by
  simp only [value,hg,PairVector.map_eval]

/-- For unit arrays the monomial is a power of `θ` times the normalized monomial. -/
theorem value_eq {θ : ℝ} {M M' : Fin 3 → ℝ} (hθ : θ ≠ 0) (h : ∑ i, M i ^ 2 = 1)
    (h' : ∑ i, M' i ^ 2 = 1) (J : Fin o → Fin 3) :
    T.value (fun u v => ∑ i, u i * v i) (fun u => u) M M' J = θ ^ T.power * T.scaled θ M M' J := by
  have hP (l : List (PairVector × PairVector)) :
      (l.map fun p => ∑ i, p.1.eval (∑ i, M i * M' i) M M' i *
        p.2.eval (∑ i, M i * M' i) M M' i).prod =
      θ ^ (l.map fun p => p.1.small + p.2.small).sum *
        (l.map fun p => ∑ i, p.1.scaled θ M M' i * p.2.scaled θ M M' i).prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have e : ∑ i, p.1.eval (∑ i, M i * M' i) M M' i * p.2.eval (∑ i, M i * M' i) M M' i =
          θ ^ p.1.small * θ ^ p.2.small *
            ∑ i, p.1.scaled θ M M' i * p.2.scaled θ M M' i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [PairVector.eval_eq hθ h h',PairVector.eval_eq hθ h h']
          ring
      simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
      rw [ih,e]
      ring
  have hS : T.scalars.map (PairScalar.eval (∑ i, M i * M' i)) =
      T.scalars.map fun f => f.scaled θ M M' :=
    List.map_congr_left fun f _ => f.eval_eq hθ h h'
  have hq : ∑ i, M i * M' i - 1 = -1 * θ ^ 2 * halfSquare θ M M' := by
    linear_combination halfSquare_unit hθ h h'
  have hh : 1 - (∑ i, M i * M' i) ^ 2 =
      θ ^ 2 * halfSquare θ M M' * (2 - θ ^ 2 * halfSquare θ M M') := by
    rw [halfSquare_unit hθ h h']
    ring
  have hp : θ ^ T.power = θ ^ T.small * (θ ^ (2 * T.a))⁻¹ * (θ ^ (2 * T.b))⁻¹ := by
    rw [power,show (T.small : ℤ) - 2 * T.a - 2 * T.b =
      (T.small : ℤ) - (2 * T.a : ℕ) - (2 * T.b : ℕ) by push_cast; ring,zpow_sub₀ hθ,zpow_sub₀ hθ]
    simp only [zpow_natCast,div_eq_mul_inv]
  have he : ((-1 : ℝ) ^ T.a)⁻¹ = (-1) ^ T.a := by rw [← inv_pow]; norm_num
  simp only [value,scaled]
  rw [hS,hP,hq,hh,hp]
  simp only [PairVector.eval_eq hθ h h',Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,small,
    div_eq_mul_inv,mul_inv,mul_pow,he,inv_pow,pow_add,pow_mul]
  ring

end NormalMonomial
end Curvature.Angular.Assembled
