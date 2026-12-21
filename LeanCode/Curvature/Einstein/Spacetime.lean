import Curvature.Einstein.Cauchy
import Curvature.Wave.System.Basic

/-!
# The time and space coordinates of the local linear system

Lemma 27.20. The spacetime point uses a Euclidean four-vector for the
metric arrays and the product model for the first-order wave system.

See `st:einstein-b:local-linear`.
-/

open Filter Module Set Matrix
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

open Sobolev (axis)

def spacetime : Wave.Point 3 ≃L[ℝ] X :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun p := point p.1 p.2
    invFun y := (y 0, spacePart y)
    left_inv := by intro p; simp
    right_inv := point_spacePart
    map_add' := by
      intro p q
      ext i
      cases i using Fin.cases <;> simp
    map_smul' := by
      intro r p
      ext i
      cases i using Fin.cases <;> simp }

@[simp] theorem spacetime_apply (p : Wave.Point 3) : spacetime p = point p.1 p.2 := rfl
@[simp] theorem spacetime_symm (x : X) : spacetime.symm x = (x 0,spacePart x) := rfl

theorem spacetime_time : spacetime (1,0) = axis 0 := by
  ext i
  cases i using Fin.cases <;> simp [axis]

theorem spacetime_space (i : Fin 3) : spacetime (0,axis i) = axis i.succ := by
  ext j
  cases j using Fin.cases <;> simp [axis]

end Curvature.Einstein
