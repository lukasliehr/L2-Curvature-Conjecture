import Curvature.Initial.Continuity.GeometricRotation.Frame
import Curvature.Initial.Continuity.Rotation.Connection

/-!
# Orthogonal invariance of the tensor lengths

For `st:initial-cont:setting`, the auxiliary orthogonal change of
the positive-root frame acts once on each covariant slot.
-/

open Matrix
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.GeometricRotation
open Parabolic.Graph (Ambient)
open RicciCoordinates (Mat)
open Sobolev (axis)

variable {Q G : Mat 3} (hQ : Qᵀ * Q = 1) (hG : G.PosDef)
local notation "L" => euclideanOperator Q
local notation "X" => (fun i => L (frame (Qᵀ * G * Q) i))
local notation "Y" => frame G

def squares {n : ℕ} (T : Ambient [×n]→L[ℝ] ℝ) (v : Fin 3 → Ambient) : ℝ :=
  ∑ a : Fin n → Fin 3, T (v ∘ a)^2

private theorem squares_succ {n : ℕ} (T : Ambient [×n+1]→L[ℝ] ℝ) (v : Fin 3 → Ambient) :
    squares T v = ∑ i, squares (T.curryLeft (v i)) v := by
  rw [squares,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  change T (v ∘ Fin.cons i a)^2 = _
  rw [Fin.comp_cons]
  rfl

private theorem squares_three (T : Ambient [×3]→L[ℝ] ℝ) (v : Fin 3 → Ambient) :
    squares T v = ∑ i, ∑ j, ∑ k, T ![v i,v j,v k]^2 := by
  simp only [squares_succ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [squares,Fintype.sum_subsingleton _ Fin.elim0]
  simp only [ContinuousMultilinearMap.curryLeft_apply]
  congr 2
  funext l
  fin_cases l <;> rfl

include hQ hG

theorem sum_frame (T : Ambient →L[ℝ] ℝ) :
    (∑ i, T (X i)^2) = ∑ i, T (Y i)^2 := by
  simp_rw [frame_eq hQ hG]
  exact Rotation.sum_sq hQ (T.comp (euclideanOperator (invRoot G)))

theorem bilinear (T : Ambient →L[ℝ] Ambient →L[ℝ] ℝ) :
    norm₂ (Qᵀ * G * Q) (fun u v => T (L u) (L v)) = norm₂ G (fun u v => T u v) := by
  unfold norm₂
  apply congrArg Real.sqrt
  refine Eq.trans (b := ∑ i, ∑ j, T (X i) (Y j)^2)
    (Finset.sum_congr rfl fun i _ => sum_frame hQ hG (T (X i))) ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => T (Y i) (Y j)^2)]
  exact Finset.sum_congr rfl fun j _ => sum_frame hQ hG (T.flip (Y j))

/-- The sum of squares is unchanged in every tensor rank. -/
theorem all_slots {n : ℕ} (T : Ambient [×n]→L[ℝ] ℝ) : squares T X = squares T Y := by
  induction n with
  | zero =>
    exact Finset.sum_congr rfl fun a _ => congrArg (fun w => T w ^ 2) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [squares_succ,squares_succ]
    simp_rw [ih]
    simp only [squares]
    rw [Finset.sum_comm,Finset.sum_comm (f := fun i a => T.curryLeft (Y i) (Y ∘ a)^2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Ambient) ℝ (Y ∘ a)
    exact sum_frame hQ hG (ev.comp T.curryLeft)

theorem trilinear (T : Ambient [×3]→L[ℝ] ℝ) :
    norm₃ (Qᵀ * G * Q) (fun u v w => T ![L u,L v,L w]) =
      norm₃ G (fun u v w => T ![u,v,w]) := by
  have he := all_slots hQ hG T
  rw [squares_three,squares_three] at he
  exact congrArg Real.sqrt he

end Curvature.Initial.Continuity.GeometricRotation
