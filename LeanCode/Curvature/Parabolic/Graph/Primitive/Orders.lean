import Curvature.Parabolic.Coefficients.Projections

/-!
# Energy identities at the numerical orders

For `sc:parabolic:geometric-reduction`, the projections from
orders 4+1 and 4+2 to orders 5 and 6 preserve the heat operator
and primitive. Adding the constant trace changes only the initial
value of the primitive.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Parabolic.Graph.Primitive
open Coefficients (lap trace5 path5 lift6)
open Energy (μ Times)
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 250000
attribute [local instance 2000] HeatInverse.normedZero

variable {T : ℝ} {hT : 0 < T}

section
variable {X Y Z U V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : Y →L[ℝ] X} {j : Z →L[ℝ] Y}

private theorem map_lift {M : Z →L[ℝ] V} {L : V →L[ℝ] X} {D : Z →L[ℝ] X}
    (hc : ∀ z, L (M z) = D z) (w : Energy.zero hT i j) :
    ∀ᵐ s ∂μ T, L (Coefficients.liftMap hT i j M w s) = D (Energy.lift w.val s) := by
  filter_upwards [Coefficients.liftMap_ae (M := M) w] with s h
  rw [h,hc]

private theorem map_path {P : Y →L[ℝ] U} {L : U →L[ℝ] X} (hc : ∀ y, L (P y) = i y)
    (v : U) (w : Energy.zero hT i j) (t : Times T) :
    L (v + Coefficients.pathMap hT i j P w t) =
      L (v + Coefficients.pathMap hT i j P w (Energy.start hT)) +
        Energy.primitive (Energy.velocity w.val) t := by
  rw [map_add,map_add,Coefficients.pathMap_apply,Coefficients.pathMap_apply,hc,hc,add_assoc]
  exact congrArg (L v + ·) (w.val.property.2 t)
end

local notation "I₄" => realLower (by norm_num : (4:ℝ) ≤ 4+1) 2 ℝ
local notation "I₅" => realLower (by norm_num : (4:ℝ)+1 ≤ 4+2) 2 ℝ
local notation "P₅" => realLower (by norm_num : (5:ℝ) ≤ 4+1) 2 ℝ
local notation "P₆" => realLower (by norm_num : (6:ℝ) ≤ 4+2) 2 ℝ

private theorem comm (u : H (4+2)) : lap (P₆ u) = realLaplace 4 2 ℝ u := by
  rw [lap,ContinuousLinearMap.comp_apply,realLower_trans,realLower_self]

theorem lap_lift (w : Energy.realZero hT 4 2) :
    ∀ᵐ s ∂μ T, lap (lift6 (hT := hT) w s) = realLaplace 4 2 ℝ (Energy.lift w.val s) :=
  map_lift (hT := hT) (i := I₄) (j := I₅) (M := P₆) (L := lap)
    (D := realLaplace 4 2 ℝ) comm w

theorem path_identity (v : H 6) (w : Energy.realZero hT 4 2) (t : Times T) :
    realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ (trace5 v + path5 (hT := hT) w t) =
      realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ (trace5 v + path5 (hT := hT) w (Energy.start hT)) +
        Energy.primitive (Energy.velocity w.val) t :=
  map_path (hT := hT) (i := I₄) (j := I₅) (P := P₅)
    (L := realLower (by norm_num : (4:ℝ) ≤ 5) 2 ℝ) (realLower_trans _ _) (trace5 v) w t

end Curvature.Parabolic.Graph.Primitive
