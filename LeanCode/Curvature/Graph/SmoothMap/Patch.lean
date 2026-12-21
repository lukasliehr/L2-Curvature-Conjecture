import Curvature.Graph.SmoothMap.Lower
import Curvature.Graph.SmoothMap.Formula

/-!
# Smooth weak mean curvature in one working chart

The map takes values in the prescribed mixed norm. The derivative
at the zero graph is represented explicitly on each patch, allowing
the geometric Jacobi identity to be used after gluing.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}
namespace Coefficients
variable {K : ℕ → ℝ} {a : X → Jet → Hess →L[ℝ] ℝ} {b : X → Jet → ℝ}
    (c : Coefficients P β V K a b) {j : Input P β E C} (hj : Admissible j U V R)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def patchMap (c : Coefficients P β V K a b) (hj : Admissible j U V R) :=
  formula ((c.leadingRow j).substitute hj) (c.lowerValue hj)

theorem patchMap_smooth : ContDiffOn ℝ ∞ (c.patchMap hj) U :=
  formula_smooth ((c.leadingRow j).smooth_substitution hj) (c.lowerValue_smooth hj)

theorem patchMap_zero : c.patchMap hj 0 = 0 := by
  rw [patchMap,formula,map_zero,c.lowerValue_zero,add_zero]

theorem patchMap_ae {z : E} (hz : z ∈ U) :
    repr (c.patchMap hj z) =ᵐ[P.μ] j.localExpression a b z :=
  (repr_add _ _).trans (((c.leadingRow j).substitute_ae hj hz z).add
    (c.lowerValue_ae hj hz))

theorem patchMap_initial (v : E) :
    repr (fderiv ℝ (c.patchMap hj) 0 v) =ᵐ[P.μ] j.linearExpression a b v := by
  rw [patchMap,formula_derivative ((c.leadingRow j).hasDerivative hj hj.zero)
    (c.lowerValue_derivative hj hj.zero),map_zero,add_zero,add_apply]
  refine (repr_add _ _).trans ?_
  filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet,
    (c.leadingRow j).substitute_ae hj hj.zero v,c.lowerOperator_ae hj hj.zero v]
    with x hx h1 h2
  rw [Pi.add_apply,h1,h2,Row.value,j.e_zero hx]
  rfl

theorem patchMap_bound {z : E} (hz : z ∈ U) :
    ‖fderiv ℝ (c.patchMap hj) z‖ ≤ firstCost C R K :=
  formula_bound ((c.leadingRow j).hasDerivative hj hz) (c.lowerValue_derivative hj hz)
    (hj.bound _ hz) ((c.leadingRow j).substitute_bound hj hz)
    ((c.leadingRow j).differential_bound hj hz) (c.lowerOperator_bound hj hz)

theorem patchMap_lipschitz {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    ‖fderiv ℝ (c.patchMap hj) z - fderiv ℝ (c.patchMap hj) w‖ ≤ secondCost C R K * ‖z-w‖ :=
  formula_lipschitz ((c.leadingRow j).hasDerivative hj hz) (c.lowerValue_derivative hj hz)
    ((c.leadingRow j).hasDerivative hj hw) (c.lowerValue_derivative hj hw)
    (hj.bound _ hz) ((c.leadingRow j).substitute_lipschitz hj hz hw)
    ((c.leadingRow j).differential_bound hj hw) ((c.leadingRow j).differential_lipschitz hj hz hw)
    (c.lowerOperator_lipschitz hj hz hw)

end Coefficients
end Curvature.Graph.SmoothMap
