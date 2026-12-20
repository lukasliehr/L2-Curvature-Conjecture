import Curvature.Angular.Rotations.Fields
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Coordinate polynomials and the rotation operators

For Lemma 80.61 (`st:angular:rotations`) we work with polynomial functions
on the ambient space. The predicate `IsPoly` has the usual algebraic
induction principle. It is equivalent to evaluation of a multivariate
polynomial. The derivative defining `R` is its linear coefficient on a
line, and can equally be taken on the orthogonal curve on the sphere.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

inductive IsPoly : (Space → ℝ) → Prop
  | const (a : ℝ) : IsPoly (fun _ => a)
  | coord (j : Fin 3) : IsPoly (fun z => z j)
  | add {p q} : IsPoly p → IsPoly q → IsPoly (fun z => p z + q z)
  | mul {p q} : IsPoly p → IsPoly q → IsPoly (fun z => p z * q z)

variable {p q : Space → ℝ}

theorem IsPoly.congr (hp : IsPoly p) (h : ∀ z, p z = q z) : IsPoly q :=
  funext h ▸ hp

theorem IsPoly.neg (hp : IsPoly p) : IsPoly (fun z => -p z) :=
  ((IsPoly.const (-1)).mul hp).congr fun _ => neg_one_mul _

theorem IsPoly.sub (hp : IsPoly p) (hq : IsPoly q) : IsPoly (fun z => p z - q z) :=
  hp.add hq.neg

theorem IsPoly.div_const (hp : IsPoly p) (r : ℝ) : IsPoly (fun z => p z / r) :=
  (hp.mul (.const r⁻¹)).congr fun _ => (div_eq_mul_inv _ _).symm

theorem IsPoly.pow (hp : IsPoly p) (n : ℕ) : IsPoly (fun z => p z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using IsPoly.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hp

theorem IsPoly.sum {ι : Type*} (s : Finset ι) {f : ι → Space → ℝ}
    (h : ∀ i ∈ s, IsPoly (f i)) : IsPoly (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPoly.const 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsPoly.continuous (hp : IsPoly p) : Continuous p := by
  induction hp with
  | const => exact continuous_const
  | coord j => exact PiLp.continuous_apply 2 _ j
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem IsPoly.integrable (hp : IsPoly p) : Integrable (fun z : Sphere => p z) σ :=
  (hp.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The induction principle covers every real polynomial in the coordinates. -/
theorem isPoly_iff_mvPolynomial :
    IsPoly p ↔ ∃ P : MvPolynomial (Fin 3) ℝ, ∀ z : Space, p z = MvPolynomial.eval z.ofLp P := by
  constructor
  · intro hp
    induction hp with
    | const a => exact ⟨MvPolynomial.C a, fun z => by simp⟩
    | coord j => exact ⟨MvPolynomial.X j, fun z => by simp⟩
    | add _ _ h k =>
      obtain ⟨P, hP⟩ := h
      obtain ⟨Q, hQ⟩ := k
      exact ⟨P + Q, fun z => by simp only [map_add, hP, hQ]⟩
    | mul _ _ h k =>
      obtain ⟨P, hP⟩ := h
      obtain ⟨Q, hQ⟩ := k
      exact ⟨P * Q, fun z => by simp only [map_mul, hP, hQ]⟩
  · rintro ⟨P, hP⟩
    rw [show p = (fun z : Space => MvPolynomial.eval z.ofLp P) from funext hP]
    clear hP
    induction P using MvPolynomial.induction_on with
    | C a => simpa using IsPoly.const a
    | add P Q h k => simpa only [map_add] using h.add k
    | mul_X P j h => simpa only [map_mul, MvPolynomial.eval_X] using h.mul (.coord j)

theorem IsPoly.on_line (hp : IsPoly p) (z v : Space) :
    ∃ P : Polynomial ℝ, ∀ t : ℝ, p (z + t • v) = P.eval t := by
  induction hp with
  | const a => exact ⟨Polynomial.C a, fun t => by simp⟩
  | coord j =>
    exact ⟨Polynomial.C (z j) + Polynomial.X * Polynomial.C (v j), fun t => by simp; ring⟩
  | add _ _ h k =>
    obtain ⟨P, hP⟩ := h
    obtain ⟨Q, hQ⟩ := k
    exact ⟨P + Q, fun t => by simp only [Polynomial.eval_add, hP, hQ]⟩
  | mul _ _ h k =>
    obtain ⟨P, hP⟩ := h
    obtain ⟨Q, hQ⟩ := k
    exact ⟨P * Q, fun t => by simp only [Polynomial.eval_mul, hP, hQ]⟩

/-- Rotation in the `i`-th coordinate plane. Its value on any polynomial
is exactly the coefficient specified in the manuscript. -/
def R (i : Fin 3) (f : Space → ℝ) (z : Space) : ℝ :=
  deriv (fun t : ℝ => f (z + t • V i z)) 0

def A (f : Space → ℝ) (z : Space) : ℝ := -∑ i, R i (R i f) z

theorem R_eq_coeff (i : Fin 3) (z : Space) {P : Polynomial ℝ}
    (h : ∀ t : ℝ, p (z + t • V i z) = P.eval t) : R i p z = P.coeff 1 := by
  unfold R
  rw [funext h, Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_derivative]
  simp

theorem IsPoly.hasDerivAt_R (hp : IsPoly p) (i : Fin 3) (z : Space) :
    HasDerivAt (fun t : ℝ => p (z + t • V i z)) (R i p z) 0 := by
  obtain ⟨P, hP⟩ := hp.on_line z (V i z)
  unfold R
  rw [funext hP, Polynomial.deriv]
  exact P.hasDerivAt 0

@[simp] theorem R_const (i : Fin 3) (a : ℝ) (z : Space) : R i (fun _ => a) z = 0 := by
  exact (hasDerivAt_const (0 : ℝ) a).deriv

@[simp] theorem R_coord (i j : Fin 3) (z : Space) : R i (fun w => w j) z = V i z j := by
  simp [R]

theorem R_add (hp : IsPoly p) (hq : IsPoly q) (i : Fin 3) (z : Space) :
    R i (fun w => p w + q w) z = R i p z + R i q z :=
  ((hp.hasDerivAt_R i z).add (hq.hasDerivAt_R i z)).deriv

theorem R_sub (hp : IsPoly p) (hq : IsPoly q) (i : Fin 3) (z : Space) :
    R i (fun w => p w - q w) z = R i p z - R i q z :=
  ((hp.hasDerivAt_R i z).sub (hq.hasDerivAt_R i z)).deriv

theorem R_mul (hp : IsPoly p) (hq : IsPoly q) (i : Fin 3) (z : Space) :
    R i (fun w => p w * q w) z = R i p z * q z + p z * R i q z := by
  simpa only [zero_smul, add_zero] using!
    ((hp.hasDerivAt_R i z).mul (hq.hasDerivAt_R i z)).deriv

theorem R_div_const (hp : IsPoly p) (a : ℝ) (i : Fin 3) (z : Space) :
    R i (fun w => p w / a) z = R i p z / a := by
  simp only [div_eq_mul_inv, R_mul hp (.const a⁻¹), R_const, mul_zero, add_zero]

theorem R_pow (hp : IsPoly p) (n : ℕ) (i : Fin 3) (z : Space) :
    R i (fun w => p w ^ n) z = n * p z ^ (n - 1) * R i p z := by
  simpa only [zero_smul, add_zero] using! ((hp.hasDerivAt_R i z).pow n).deriv

theorem R_sum {ι : Type*} (s : Finset ι) {f : ι → Space → ℝ}
    (h : ∀ a ∈ s, IsPoly (f a)) (i : Fin 3) (z : Space) :
    R i (fun w => ∑ a ∈ s, f a w) z = ∑ a ∈ s, R i (f a) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ b ∈ s, IsPoly (f b) := fun b hb => h b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha, R_add (h a (Finset.mem_insert_self _ _))
      (IsPoly.sum s hs), ih hs]

theorem isPoly_V (i j : Fin 3) : IsPoly (fun z => V i z j) := by
  fin_cases i <;> fin_cases j <;> simp [V] <;>
    first | exact .const _ | exact .coord _ | exact (IsPoly.coord _).neg

theorem IsPoly.rot (hp : IsPoly p) (i : Fin 3) : IsPoly (R i p) := by
  induction hp with
  | const a => exact (IsPoly.const 0).congr fun z => (R_const i a z).symm
  | coord j => exact (isPoly_V i j).congr fun z => (R_coord i j z).symm
  | add h k h' k' => exact (h'.add k').congr fun z => (R_add h k i z).symm
  | mul h k h' k' => exact ((h'.mul k).add (h.mul k')).congr fun z => (R_mul h k i z).symm

theorem IsPoly.laplacian (hp : IsPoly p) : IsPoly (A p) :=
  (IsPoly.sum Finset.univ (f := fun i => R i (R i p)) fun i _ => (hp.rot i).rot i).neg

/-- The orthogonal path through a point has the same derivative on every
polynomial as the line whose velocity is the rotation vector. -/
theorem IsPoly.rotation_deriv (hp : IsPoly p) (i : Fin 3) (z : Space) :
    HasDerivAt (fun t => p (rotation i t z)) (R i p z) 0 := by
  induction hp with
  | const a =>
    rw [R_const]
    exact hasDerivAt_const _ _
  | coord j =>
    rw [R_coord]
    exact rotation_derivative i z j
  | add h k h' k' =>
    rw [R_add h k]
    exact h'.add k'
  | mul h k h' k' =>
    rw [R_mul h k]
    simpa only [rotation_zero] using! h'.mul k'

/-- The operation on the sphere is independent of the ambient polynomial. -/
theorem R_congr (hp : IsPoly p) (hq : IsPoly q) (h : ∀ z : Sphere, p z = q z)
    (i : Fin 3) (z : Sphere) : R i p z = R i q z := by
  have he : (fun t => p (rotation i t z)) = (fun t => q (rotation i t z)) :=
    funext fun t => h (rotate (rotation i t) z)
  have hh := hp.rotation_deriv i z
  rw [he] at hh
  exact hh.unique (hq.rotation_deriv i z)

end Curvature.Angular
