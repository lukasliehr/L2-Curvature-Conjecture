import Curvature.Initial.Strip.FlatBounds.Geometry

/-!
# All spatial bounds for a zero-size input

Part (2) of `st:PI-regx:forced-strip:theorem`. The zero-size branch
requires no improvement witness to establish the inequalities.
The supplied positive constants may be the very same ones used for
positive sizes. The last theorem uses the actual parent of each
incoming prefix.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Strip.Flat
open Continuity (incoming_prefix)
open SpatialBounds (Geometry Bounds)
open RicciCoordinates (Mat)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1)
include hQ

theorem geometry (b c CL CG : ℝ) :
    Geometry b c Q I (incoming hQ).solution.f (incoming hQ).solution.dt 0 CL CG := by
  rw [height hQ,dt hQ]
  refine ⟨?_,fun w _ => ?_,fun w _ => ?_,fun w _ => ?_,?_⟩
  · rw [geometricSum_zero hQ]
    exact zero_le
  · rw [rotate_I hQ,pointError_zero,mul_zero]
  · rw [rotate_I hQ,lapse_one,sub_self,abs_zero,mul_zero]
  · rw [rotate_I hQ,Bγ_zero,theta_size_zero,partialLength_zero,add_zero,mul_zero]
  · rw [rotate_I hQ,BγSize_zero]
    exact zero_le

variable {b D₀ CL CG : ℝ}

theorem bounds_at (b c : ℝ) (hD : 0 < D₀) (hL : 0 < CL) (hG : 0 < CG) :
    Bounds b c Q I (incoming hQ).solution.f (incoming hQ).solution.dt 0 D₀ CL CG :=
  ⟨le_rfl,hD,hL,hG,norms hQ b c D₀ CL,geometry hQ b c CL CG⟩

theorem bounds (hb : b ∈ Icc (-1:ℝ) 2)
    (hD : 0 < D₀) (hL : 0 < CL) (hG : 0 < CG) :
    Bounds b (incoming_prefix (incoming hQ)
      ⟨(by norm_num : (-2:ℝ) ≤ -1).trans hb.1,hb.2⟩ (WithTop.coe_lt_top b)).cap
      Q I (incoming hQ).solution.f (incoming hQ).solution.dt 0 D₀ CL CG :=
  bounds_at hQ b _ hD hL hG

end Curvature.Initial.Strip.Flat
