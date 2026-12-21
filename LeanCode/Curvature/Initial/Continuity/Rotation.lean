import Curvature.Initial.Continuity.Rotation.Orders
import Curvature.Measure.Transport

/-!
# Optional horizontal changes of orthogonal axes

Definition 45.1(A2) (`st:initial-cont:setting`). Compose the fixed
rotation with diag(P,1). The third column is unchanged, and the
Cartesian norm calculations hold in either horizontal orientation.
-/

open Matrix MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Rotation

open Parabolic.Graph (Field Ambient Plane point)
open RicciCoordinates (Mat)
open Sobolev (axis)
open Local (rotate iso)

def block (P : Mat 2) : Mat 3 :=
  !![P 0 0,P 0 1,0;P 1 0,P 1 1,0;0,0,1]

theorem block_orthogonal {P : Mat 2} (hP : Pᵀ * P = 1) :
    (block P)ᵀ * block P = 1 := by
  have he (i j : Fin 2) := congrArg (fun M : Mat 2 => M i j) hP
  have h₀ := he 0 0
  have h₁ := he 0 1
  have h₂ := he 1 0
  have h₃ := he 1 1
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h₀ h₁ h₂ h₃
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,Matrix.mul_apply,Fin.sum_univ_three,h₀,h₁,h₂,h₃]

theorem block_apply (P : Mat 2) (y : Plane) (z : ℝ) :
    euclideanOperator (block P) (point y z) = point (euclideanOperator P y) z := by
  have h₀ (u : Plane) : point u z 0 = u 0 := Parabolic.Graph.point_horizontal u z 0
  have h₁ (u : Plane) : point u z 1 = u 1 := Parabolic.Graph.point_horizontal u z 1
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [block,h₀,h₁,euclideanOperator_apply,
    dotProduct,Fin.sum_univ_three]
  all_goals
    change _ = P _ ⬝ᵥ y.ofLp
    rw [dotProduct,Fin.sum_univ_two]

theorem block_axis (P : Mat 2) : euclideanOperator (block P) (axis 2) = axis 2 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [block,axis,euclideanOperator_apply]

theorem horizontal {P : Mat 2} {Q : Mat 3} (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1) :
    (Q * block P)ᵀ * (Q * block P) = 1 ∧
    euclideanOperator (Q * block P) (axis 2) = euclideanOperator Q (axis 2) ∧
    (∀ y z, euclideanOperator (Q * block P) (point y z) =
      euclideanOperator Q (point (euclideanOperator P y) z)) ∧
    ∀ g : Field, rotate (Q * block P) g = rotate (block P) (rotate Q g) := by
  refine ⟨?_,by rw [euclideanOperator_mul,block_axis],
    fun y z => by rw [euclideanOperator_mul,block_apply],?_⟩
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ Q,hQ,Matrix.one_mul,
      block_orthogonal hP]
  · intro g
    funext x
    simp only [rotate,euclideanOperator_mul,transpose_mul,Matrix.mul_assoc]

theorem completed {Q : Mat 3} (hQ : Qᵀ * Q = 1) {E : Type*} [NormedAddCommGroup E]
    (p : ℝ≥0∞) (u : Ambient → E) :
    eLpNorm (α := NullMeasurableSpace Ambient volume) (u ∘ (euclideanOperator Q)) p
      (volume : Measure Ambient).completion =
    eLpNorm (α := NullMeasurableSpace Ambient volume) u p (volume : Measure Ambient).completion := by
  have hv : MeasurePreserving (iso hQ).toMeasurableEquiv volume volume := (iso hQ).measurePreserving
  exact Transport.norm (Transport.completed_preserving hv) p u

end Curvature.Initial.Continuity.Rotation
