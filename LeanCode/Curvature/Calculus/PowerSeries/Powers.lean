import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars

/-!
# Labelled derivatives of powers in a noncommutative algebra

Part 2, Lemma 7.7 (`st:fm007-1:power-series`), single powers. Embeddings
from labelled directions into the set of factors specify the words.
No norm-one hypothesis is imposed on the unit. The sharp estimate uses
that a positive power is a product of a nonempty family.
-/

open Filter Set
open scoped ContDiff

noncomputable section

namespace Curvature.PowerSeries

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {k n : ℕ}

/-- The product is in increasing order of the positions, with every
label inserted exactly once, in the slot given by the embedding. -/
def word (z : A) (v : Fin k → A) (e : Fin k ↪ Fin n) : A := by
  classical
  exact (List.ofFn (fun j : Fin n ↦
    if h : j ∈ range e then v (e.toEquivRange.symm ⟨j, h⟩) else z)).prod

private def diag (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (n : ℕ) :
    A →L[ℝ] (Fin n → A) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ A

private theorem power_eq (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] (n : ℕ) :
    (fun z : A ↦ z ^ n) = (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A) ∘ diag A n := by
  funext z
  change _ = (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A) (fun _ ↦ z)
  simp [ContinuousMultilinearMap.mkPiAlgebraFin_apply]

theorem iteratedFDeriv_power (n k : ℕ) (z : A) (v : Fin k → A) :
    iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z v = ∑ e : Fin k ↪ Fin n, word z v e := by
  classical
  let T := ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A
  rw [power_eq A n, ContinuousLinearMap.iteratedFDeriv_comp_right _ T.contDiff _ le_rfl,
    T.iteratedFDeriv_eq]
  simp only [ContinuousMultilinearMap.iteratedFDeriv,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, sum_apply,
    ContinuousMultilinearMap.iteratedFDerivComponent_apply, Pi.compRightL_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [show T = _ from rfl, ContinuousMultilinearMap.mkPiAlgebraFin_apply, word]
  congr 2
  funext j
  by_cases h : j ∈ range e <;> simp [h, diag]
  rw [Subsingleton.elim (fun a b : Fin n ↦ Classical.propDecidable (a = b))
    (instDecidableEqFin n)]

theorem norm_iteratedFDeriv_power_bound (n k : ℕ) (z : A) :
    ‖iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z‖ ≤
      (n.descFactorial k : ℝ) * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A‖ * ‖z‖ ^ (n-k) := by
  let T := ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A
  let D := diag A n
  have hd (x) : ‖D x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun _ ↦ le_rfl
  have hd' : ‖D‖ ≤ 1 := D.opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul]; exact hd x
  rw [power_eq A n, ContinuousLinearMap.iteratedFDeriv_comp_right _ T.contDiff _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have h := T.norm_iteratedFDeriv_le k (D z)
  rw [Fintype.card_fin] at h
  have hh : (∏ _i : Fin k, ‖D‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ ↦ norm_nonneg D) (fun _ _ ↦ hd')
  refine (mul_le_of_le_one_right (norm_nonneg _) hh).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd z) _) (by positivity)

theorem norm_iteratedFDeriv_power (hk : 1 ≤ k) (hkn : k ≤ n) (z : A) :
    ‖iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z‖ ≤
      (n.factorial : ℝ) / ((n-k).factorial : ℝ) * ‖z‖ ^ (n-k) := by
  have he : (n.descFactorial k : ℝ) = (n.factorial : ℝ) / ((n-k).factorial : ℝ) := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact_mod_cast Nat.factorial_mul_descFactorial hkn
  refine (norm_iteratedFDeriv_power_bound n k z).trans ?_
  rw [← he]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le_of_pos (hk.trans hkn))) (by positivity)

theorem iteratedFDeriv_power_zero (hnk : n < k) (z : A) :
    iteratedFDeriv ℝ k (fun x : A ↦ x ^ n) z = 0 := by
  apply norm_le_zero_iff.mp
  simpa only [Nat.descFactorial_eq_zero_iff_lt.mpr hnk, Nat.cast_zero, zero_mul] using
    norm_iteratedFDeriv_power_bound n k z

end Curvature.PowerSeries
