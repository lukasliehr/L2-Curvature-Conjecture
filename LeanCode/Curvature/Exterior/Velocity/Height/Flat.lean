import Curvature.Einstein.Cauchy
import Curvature.Parabolic.GraphSetting.Coordinates

/-!
# Time and space components in the flat comparison metric

For `st:fd094-1:velocity` and `st:fd094-1:graph-domain`, these
formulas keep the minus sign in the time column.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Curvature.Exterior.Velocity

open Einstein (X eta spacePart)
open RicciCoordinates (form)
open Sobolev (axis)

theorem flat_self (u : X) : form eta.val u u = -(u 0)^2 + ‖spacePart u‖^2 := by
  rw [Parabolic.Graph.form_dot,EuclideanSpace.real_norm_sq_eq,dotProduct,Fin.sum_univ_succ]
  simp [eta,Einstein.symmetric,mulVec_diagonal,spacePart,sq]

theorem flat_time (u : X) : form eta.val u (axis 0) = -u 0 := by
  simp [RicciCoordinates.form_apply,eta,Einstein.symmetric,diagonal_apply,axis,mul_ite,ite_mul]

theorem flat_axis (u : X) (i : Fin 3) : form eta.val u (axis i.succ) = u i.succ := by
  simp [RicciCoordinates.form_apply,eta,Einstein.symmetric,diagonal_apply,axis,mul_ite,ite_mul]

end Curvature.Exterior.Velocity
