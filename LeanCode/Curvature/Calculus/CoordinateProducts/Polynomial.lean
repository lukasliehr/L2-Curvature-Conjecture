import Curvature.Calculus.CoordinateProducts.Leibniz
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight

/-!
# Sharp monomial counts for coordinate derivatives

Part 20, `st:fm208-1:coordinate-products` (2). For a product of degree
`a + 1`, group the derivatives by the subindex assigned to its first
`a` factors. The weighted binomial sum gives exactly `(a + 1)^j`.
-/

open Set

noncomputable section

namespace Curvature.CoordinateProducts
open Sobolev Mixed

variable {d m : ℕ} {U : Set (Domain d)} {x : Domain d}
    {ι : Type*} {f : ι → Domain d → ℝ} {B : ℝ} {α : MultiIndex d}

theorem binomial_weighted (a : ℝ) (α : MultiIndex d) :
    (∑ β ∈ subindices α, (binomial α β : ℝ) * a ^ (∑ j, β j)) =
      (a + 1) ^ (∑ j, α j) := by
  induction α using index_induction with
  | base => simp
  | step α i ih =>
    have h := sum_binomial_step α i (fun β _ => a ^ (∑ j, β j))
    simp only [nsmul_eq_mul, order_step, pow_succ] at h
    rw [h, order_step, pow_succ, ← ih, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem regular_eval (hf : ∀ i, ContDiffOn ℝ m (f i) U) (P : MvPolynomial ι ℝ) :
    ContDiffOn ℝ m (fun y => MvPolynomial.eval (fun i => f i y) P) U := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact contDiffOn_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (hf i)

private theorem constant (c : ℝ) (α : MultiIndex d) :
    derivs axis α (fun _ => c) = fun _ => c * (0 : ℝ) ^ (∑ j, α j) := by
  induction α using index_induction with
  | base => simp
  | step α i ih =>
    funext y
    rw [derivs_step axis contDiffOn_const isOpen_univ α i (mem_univ y), ih]
    rw [order_step, pow_succ]
    simp

private theorem exponent_induction {motive : (ι →₀ ℕ) → Prop} (ν : ι →₀ ℕ)
    (base : motive 0) (step : ∀ ν i, motive ν → motive (ν + Finsupp.single i 1)) :
    motive ν := by
  induction ν using Finsupp.induction₂ with
  | zero => exact base
  | add_single i n ν _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc]
      exact step _ _ h

/-- The factor `0^0 = 1` includes the constant monomial at order zero. -/
theorem monomial_bound (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ i, ContDiffOn ℝ m (f i) U)
    (hB : 0 ≤ B) (hb : ∀ i γ, (∑ j, γ j) ≤ m → |derivs axis γ (f i) x| ≤ B)
    (ν : ι →₀ ℕ) (c : ℝ) (hα : (∑ j, α j) ≤ m) :
    |derivs axis α (fun y => MvPolynomial.eval (fun i => f i y)
      (MvPolynomial.monomial ν c)) x| ≤
      |c| * (ν.degree : ℝ) ^ (∑ j, α j) * B ^ ν.degree := by
  induction ν using exponent_induction generalizing α with
  | base => simp [constant, abs_mul, abs_pow]
  | step ν i ih =>
    let q := fun y => MvPolynomial.eval (fun k => f k y) (MvPolynomial.monomial ν c)
    have hq : ContDiffOn ℝ m q U := regular_eval hf _
    have he : (fun y => MvPolynomial.eval (fun k => f k y)
        (MvPolynomial.monomial (ν + Finsupp.single i 1) c)) = fun y => f i y • q y := by
      funext y
      simp [MvPolynomial.monomial_add_single, q, mul_comm]
    rw [he, leibniz hU (hf i) hq hα hx, map_add, Finsupp.degree_single,
      Nat.cast_add, Nat.cast_one, ← binomial_weighted, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have h₁ := hb i (α-β) ((order_le (show α-β ≤ α from fun _ => Nat.sub_le _ _)).trans hα)
    have h₂ : |derivs axis β q x| ≤ |c| * (ν.degree : ℝ) ^ (∑ j, β j) * B ^ ν.degree :=
      ih ((order_le (mem_subindices.mp hβ)).trans hα)
    rw [nsmul_eq_mul, smul_eq_mul, abs_mul, abs_mul, Nat.abs_cast, pow_succ]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _) hB)
      (Nat.cast_nonneg _)).trans_eq ?_
    ring

/-- The exact coefficient bound, with the contribution at zero separated. -/
def bound (P : MvPolynomial ι ℝ) (B : ℝ) (j : ℕ) : ℝ :=
  (∑ ν ∈ P.support with 0 < ν.degree,
    |P.coeff ν| * (ν.degree : ℝ) ^ j * B ^ ν.degree) +
    if j = 0 then |P.coeff 0| else 0

private theorem sum_bound (P : MvPolynomial ι ℝ) (B : ℝ) (j : ℕ) :
    (∑ ν ∈ P.support, |P.coeff ν| * (ν.degree : ℝ) ^ j * B ^ ν.degree) = bound P B j := by
  classical
  unfold bound
  rw [← Finset.sum_filter_add_sum_filter_not P.support (fun ν => 0 < ν.degree)]
  congr 1
  simp only [not_lt, Nat.le_zero, Finsupp.degree_eq_zero_iff, Finset.sum_filter]
  by_cases hj : j = 0
  · simp [hj, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    intro h
    rw [h, abs_zero]
  · simp [hj, Finset.sum_ite_eq', zero_pow hj]

/-- At an interior point only the derivatives at that point enter the bound. -/
theorem polynomial_bound (hU : IsOpen U) (hx : x ∈ U) (hf : ∀ i, ContDiffOn ℝ m (f i) U)
    (hB : 0 ≤ B) (hb : ∀ i γ, (∑ j, γ j) ≤ m → |derivs axis γ (f i) x| ≤ B)
    (P : MvPolynomial ι ℝ) (hα : (∑ j, α j) ≤ m) :
    |derivs axis α (fun y => MvPolynomial.eval (fun i => f i y) P) x| ≤
      bound P B (∑ j, α j) := by
  let g (ν : ι →₀ ℕ) (y : Domain d) :=
    MvPolynomial.eval (fun i => f i y) (MvPolynomial.monomial ν (P.coeff ν))
  have hg (ν) (_ : ν ∈ P.support) : ContDiffOn ℝ m (g ν) U := regular_eval hf _
  have he : (fun y => MvPolynomial.eval (fun i => f i y) P) =
      fun y => ∑ ν ∈ P.support, g ν y := by
    funext y
    simpa only [map_sum] using congrArg (MvPolynomial.eval (fun i => f i y)) P.as_sum
  rw [he, derivs_sum hU hg hα hx, ← sum_bound]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ =>
    monomial_bound hU hx hf hB hb ν (P.coeff ν) hα)

end Curvature.CoordinateProducts
