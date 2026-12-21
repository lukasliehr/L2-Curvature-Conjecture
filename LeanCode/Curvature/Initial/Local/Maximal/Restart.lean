import Curvature.Initial.Local.Maximal.Start
import Curvature.Parabolic.Graph.Individual

/-!
# Restart at an arbitrary real time

Corollary 44.5 uses the common duration from Proposition 20.19.
The offset in the original equation becomes the first time of the
new path, including the derivative at that endpoint.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.Local.Maximal
open Parabolic
open Parabolic.Graph (Field Label Plane rhs strip)
open Parabolic.Continuation (domain ε₀)
open Sobolev (Hs Domain)
open Parabolic.Graph.Reduction (orderSix initialSlope individual time time_pos)
open Parabolic.Continuation.Windows (path slide shiftedHeight shifted_value shifted_equation)
local notation "rep" => Hs.realRepresentative
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 350000

variable {a T R : ℝ} {g k : Field}

private theorem from_family (F : Graph.Reduction.Family 0) (hz : 0 ∈ F.Λ) :
    ∃ p : Continuation.Path (Icc F.c (F.c+F.T)), Solves (F.g 0) (F.k 0) p ∧
      ∀ y, p.height (F.c,y) = F.c + rep (F.v 6 0) y := by
  refine ⟨path (slide F.c F.result) hz,fun _ hs => shifted_equation _ _ F.c F.result hz
    (fun t ht y => F.equation hz ht y) hs,?_⟩
  intro y
  rw [shifted_value F.c F.result hz (left_mem_Icc.mpr
    (lt_add_of_pos_right _ F.T_pos).le), sub_self]
  exact F.initial hz y

theorem restart (D : Prepared R g k) : Restart g k := by
  intro K _
  let M := Graph.size 6 g k
  refine ⟨time K R M,time_pos ..,?_⟩
  intro s v hv hk hs
  have h (j : ℕ) : realLower (Nat.cast_nonneg j) 2 ℝ (v j) =
      realLower (by norm_num : (0:ℝ) ≤ ((0:ℕ):ℝ)) 2 ℝ (v 0) := by
    rw [← hv j,realLower_trans]
  have hm : Graph.size 6 g k ≤ M := le_rfl
  let F := individual s D.toData D.small hm v h hk hs
  have H := from_family F (show 0 ∈ F.Λ from mem_univ (0 : Domain 0))
  simp only [Graph.Reduction.Family.T,F,individual] at H
  exact H

end Curvature.Initial.Local.Maximal
