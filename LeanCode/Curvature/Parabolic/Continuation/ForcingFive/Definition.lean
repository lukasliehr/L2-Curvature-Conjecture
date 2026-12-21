import Curvature.Parabolic.Continuation.GraphEquation.Rewrite
import Curvature.Parabolic.Continuation.Threshold
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# The forcing and its uniform constant

For `st:strip:forcing-five` the constant depends only on upper
bounds D for the data radius and M for the sixth-order size.
The two lowered norms use the same ninth-order class.
-/

open MeasureTheory Metric
noncomputable section

namespace Curvature.Parabolic.Continuation.ForcingFive

open Graph (Plane Field)
open Graph.Coefficient (cost)
open Sobolev (classicalGradient axis)
open Threshold (Gstar Nstar)

def F (g k : Field) (s : ℝ) (r : Plane → ℝ) (x : Plane) :=
  let p := classicalGradient r
  (∑ i, ∑ j, A₀ g s x (r x) (p x) i j * fderiv ℝ p x (axis i) j) +
    lower g k s x (r x) (p x)

def sixth (u : H 9) := ‖realLower (show (6:ℝ) ≤ 9 by norm_num) 2 ℝ u‖
def seventh (u : H 9) := ‖realLower (show (7:ℝ) ≤ 9 by norm_num) 2 ℝ u‖

def disk (D M : ℝ) : Plane → ℝ :=
  (closedBall 0 D).indicator (fun _ => cost 5 1 M)

def diskCost (D M : ℝ) := lpNorm (disk D M) 2 volume

def perTerm (D M : ℝ) := 1 + diskCost D M + cost 5 1 M * Gstar^6

def constant (D M : ℝ) := max 1 (Nstar * perTerm D M)

theorem constant_one (D M : ℝ) : 1 ≤ constant D M := le_max_left _ _

end Curvature.Parabolic.Continuation.ForcingFive
