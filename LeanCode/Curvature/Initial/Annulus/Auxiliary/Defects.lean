import Curvature.Initial.Annulus.Auxiliary.Defects.Covariant
import Curvature.Initial.Annulus.Auxiliary.Defects.Frame

/-!
# First-order defect estimates for the auxiliary data

Lemma 46.3 (`st:initial-defects:aux`), part (3). The constant
is fixed by the common order-three annular bound before the data,
size and point. Both the Cartesian and geometric estimates use it.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary
open Parabolic
open Defects (Sample cNorm_one)
open Weighted (JetIndex)

theorem defects (L : ℝ) (hL : 1 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {g k : Graph.Field} (_h : Continuation.Data 1 (1/2) 2 g k)
      {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → annularNorm g k 3 ≤ ENNReal.ofReal (L*ε) →
      (∀ x, ‖x‖ ≤ 3/4 ∨ 1 ≤ ‖x‖ → E g k x = 0 ∧ J g k x = 0) →
      defectNorm g k ≤ ENNReal.ofReal (K*ε) ∧ ∀ x, defectLength g k x ≤ K*ε := by
  obtain ⟨A,hA,ha⟩ := Defects.energy_global hL
  obtain ⟨B,hB,hb⟩ := Defects.momentum_global hL
  obtain ⟨C,hC,hc⟩ := Defects.cov_global hL
  let d := (Fintype.card (JetIndex 1) : ℝ)
  let K := max 1 (max (d * (A+B)) (19*A + 6*B + 108*C))
  refine ⟨K,le_max_left _ _,?_⟩
  intro g k h ε hε hsmall hn hz
  let D : Sample L := ⟨g,k,h,ε,hε,hsmall,hn,hz⟩
  have h₁ : d * (A+B) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 19*A + 6*B + 108*C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  constructor
  · refine (add_le_add (cNorm_one (mul_nonneg hA hε) (ha D))
      (cNorm_one (mul_nonneg hB hε) (hb D))).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (le_of_eq (show d*(A*ε) + d*(B*ε) = d*(A+B)*ε by ring))
      (mul_le_mul_of_nonneg_right h₁ hε)
  · intro x
    have H := add_le_add (add_le_add (add_le_add (ha D x).1
      (Defects.dE_bound (D := D) (x := x) (mul_nonneg hA hε) (ha D x).2))
      (Defects.J_bound (D := D) (x := x) (mul_nonneg hB hε) (hb D x).1))
      (Defects.cov_bound (D := D) (x := x) (mul_nonneg hC hε) (hc D x))
    refine H.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hε))
    change A*ε + 3*(6*(A*ε)) + 3*(B*ε*2) + 108*(C*ε) ≤ _
    exact le_of_eq (by ring)

end Curvature.Initial.Annulus.Auxiliary
