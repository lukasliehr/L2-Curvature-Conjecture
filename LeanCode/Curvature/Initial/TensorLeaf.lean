import Curvature.Initial.TensorLeaf.Operators

/-!
# Fixed-leaf tensor data

Definition `st:fm068-1:leaf`. The plane is given in its specified
global chart by `Heat.Plane.Comparable`. The same tensor bundle
provides the real and complex pivots, their area measure, their
closed forms and both realizations of the heat generator.
-/

open Filter MeasureTheory
open scoped InnerProductSpace
noncomputable section

namespace Curvature.Initial.TensorLeaf
open Heat.Plane (X Comparable)
open Sharp.Frame (ListSpace)
open Sobolev.Complexified (ofPair)

theorem fibre_sq {m : ℕ} (u v : ListSpace m) :
    ‖ofPair u v‖ ^ 2 = ∑ w, ‖(⟨u w,v w⟩ : ℂ)‖ ^ 2 := by
  rw [Sobolev.Complexified.norm_ofPair_sq,PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by
    simp only [Complex.sq_norm,Complex.normSq_mk,Real.norm_eq_abs,sq_abs]
    rw [sq,sq]

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 320000

variable {c : ℝ} (P : Comparable c) (m : ℕ)

theorem next_pairing (u v : Hnext P m) :
    ⟪v,u⟫_ℂ = ∫ x, P.formPair x
      (((bundle P m).formCoords P).representative u x)
      (((bundle P m).formCoords P).representative v x) ∂P.μ := by
  let B := bundle P m
  have hh := ((B.formCoords P).pairing ((B.formCoords P).mem_representative u)
    ((B.formCoords P).mem_representative v)).2
  simpa only [(B.formCoords P).classOf_representative,B.form_encode_pair] using! hh

end Curvature.Initial.TensorLeaf
