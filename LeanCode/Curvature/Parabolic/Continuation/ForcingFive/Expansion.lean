import Curvature.Parabolic.Continuation.ForcingFive.Expansion.Leibniz

/-!
# The full expansion of an ordered derivative of the graph forcing

Lemma `st:strip:forcing-five`, step 2. For each string the result is
a sum over a list, retaining multiplicities. The bounds on each term
are in `good` and the bound for the length of the list is `count`.
-/

open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive.Expansion

open Graph (Plane)
open Sobolev (axis classicalGradient directional)

def evaluate (a : Family) (s : ℝ) (r : Plane → ℝ) (ts : List Term) (x : Plane) :=
  (ts.map (fun t => t.value a s r x)).sum

theorem evaluate_cons (a : Family) (s : ℝ) (r : Plane → ℝ) (t : Term) (ts : List Term) :
    evaluate a s r (t::ts) = fun x => t.value a s r x + evaluate a s r ts x := by
  ext x
  simp [evaluate]

theorem evaluate_initial (a : Family) (s : ℝ) (r : Plane → ℝ) :
    evaluate a s r initial = forcing a s r := by
  funext x
  simp only [evaluate,initial,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Term.value,List.prod_nil,List.prod_cons,Factor.value,directional,forcing,Fin.sum_univ_two]
  ring

variable {a : Family} (ha : ∀ i, ContDiff ℝ ∞ (a i)) (s : ℝ)
    {r : Plane → ℝ} (hr : ContDiff ℝ ∞ r)
include ha hr

theorem evaluate_smooth (ts : List Term) : ContDiff ℝ ∞ (evaluate a s r ts) := by
  induction ts with
  | nil => exact contDiff_const
  | cons t ts ih =>
    rw [evaluate_cons]
    exact (value_smooth hr ha s t).add ih

theorem evaluate_derivative (i : Fin 2) (ts : List Term) (x : Plane) :
    fderiv ℝ (evaluate a s r ts) x (axis i) = evaluate a s r (ts.flatMap (step i)) x := by
  induction ts with
  | nil =>
    change fderiv ℝ (fun _ : Plane => (0:ℝ)) x (axis i) = (0:ℝ)
    simp
  | cons t ts ih =>
    rw [evaluate_cons,fderiv_fun_add ((value_smooth hr ha s t).differentiable (by simp) x)
      ((evaluate_smooth ha s hr ts).differentiable (by simp) x),_root_.add_apply,
      value_derivative hr ha s,ih]
    simp only [evaluate,List.flatMap_cons,List.map_append,List.sum_append]

theorem expansion (l : List (Fin 2)) (x : Plane) :
    directional (l.map axis) (forcing a s r) x =
      ((terms l).map (fun t => t.value a s r x)).sum := by
  change _ = evaluate a s r (terms l) x
  induction l generalizing x with
  | nil => exact congrFun (evaluate_initial a s r).symm x
  | cons i l ih =>
    rw [List.map_cons,directional,funext ih,terms]
    exact evaluate_derivative ha s hr i _ x

end Curvature.Parabolic.Continuation.ForcingFive.Expansion
