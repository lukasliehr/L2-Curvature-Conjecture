import Curvature.Initial.Local.Maximal.Start

/-!
# The supremum of the initial slope

In Corollary 44.5 even a real supremum is legitimate at the initial
slice. Embedding the first jet at order two gives boundedness before
using the strict inequality on the supremum.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane rhs strip)
open Parabolic.Continuation (domain ε₀)
open Sobolev (Hs Domain)
open Parabolic.Graph.Reduction (orderSix initialSlope)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false

def initialBound (v : Trace) := ⨆ y, ‖initialSlope (orderSix (v 6)) y‖

theorem initial_le (v : Trace) (y : Plane) :
    ‖initialSlope (orderSix (v 6)) y‖ ≤ initialBound v := by
  let z := jetOf (by norm_num : (2:ℝ)+1 ≤ 6) (orderSix (v 6))
  have hs (x : Plane) (i : Fin 2) :
      initialSlope (orderSix (v 6)) x i = rep z x i.succ :=
    ((jetOf_value (by norm_num : (1:ℝ) < 2) (by norm_num : (2:ℝ)+1 ≤ 6)
      (orderSix (v 6)) x).2 i).symm
  refine le_ciSup (f := fun x => ‖initialSlope (orderSix (v 6)) x‖) ?_ y
  refine ⟨CS * ‖z‖,?_⟩
  rintro _ ⟨x,rfl⟩
  refine le_trans ?_ (CS_bound z x)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ (n := 2)]
  simp_rw [hs]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem initial_gradient (v : Trace) (y : Plane) :
    initialSlope (orderSix (v 6)) y = Sobolev.classicalGradient (rep (v 6)) y := by
  unfold orderSix initialSlope
  rw [realLower_value (by norm_num)]
  rfl

end Curvature.Initial.Local.Maximal
