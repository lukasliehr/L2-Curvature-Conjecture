import Curvature.Initial.SmoothProfile.Angular

/-!
# Projection bounds for differentiated states

Subtract the fixed flat state before each spatial derivative.
This removes the radial direction slot and all constant pieces.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {P : Parameters} {ε : ℝ} (D : Input P ε) (w : Sphere) (x : Space)

def error (x : Space) := Z D w x - State.flat w

theorem error_smooth : ContDiff ℝ ∞ (error D w) := (Z_spatial D w).sub contDiff_const

theorem direction_error : direction ∘ error D w = fun _ => 0 := by
  funext y
  rw [Function.comp_apply,error,map_sub,direction_Z]
  exact sub_self _

theorem metric_error : metric ∘ error D w = D.metricError := by
  funext y
  rw [Function.comp_apply,error,map_sub,metric_Z]
  exact add_sub_cancel_right _ _

theorem lapse_error : lapse ∘ error D w = fun y => D.graph.a w y - 1 := by
  funext y
  rw [Function.comp_apply,error,map_sub,lapse_Z]
  rfl

theorem normal_error_eq : normal ∘ error D w = D.normalError w := by
  funext y
  rw [Function.comp_apply,error,map_sub,normal_Z]
  rfl

theorem error_bound :
    ‖Z D w x - State.flat w‖ ≤ ‖D.metricError x‖ + ‖D.graph.a w x - 1‖ + ‖D.normalError w x‖ := by
  refine (state_norm (error D w x)).trans ?_
  simp only [← Function.comp_apply (g := error D w),direction_error,metric_error,
    lapse_error,normal_error_eq,norm_zero,zero_add]
  exact le_rfl

theorem dZ_bound : ‖fderiv ℝ (Z D w) x‖ ≤ ‖fderiv ℝ D.metricError x‖ +
    ‖fderiv ℝ (D.graph.a w) x‖ + ‖fderiv ℝ (D.normalError w) x‖ := by
  have hd := (error_smooth D w).differentiable (by simp) x
  have he : fderiv ℝ (Z D w) x = fderiv ℝ (error D w) x :=
    (fderiv_sub_const (State.flat w)).symm
  rw [he]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (state_norm _).trans ?_
  simp only [proj_first _ hd,direction_error,metric_error,lapse_error,normal_error_eq,
    fderiv_const_apply,zero_apply,norm_zero,zero_add,fderiv_sub_const,add_mul]
  exact add_le_add (add_le_add (ContinuousLinearMap.le_opNorm _ v)
    (ContinuousLinearMap.le_opNorm _ v)) (ContinuousLinearMap.le_opNorm _ v)

theorem dY_bound (i : Fin 2) :
    ‖fderiv ℝ (fun y => Y D w y i) x‖ ≤ ‖fderiv ℝ (D.angularLapse w) x‖ +
      ‖fderiv ℝ (D.angularError w) x‖ := by
  let e := fun y => Y D w y i - Y₀ w i
  have hd : DifferentiableAt ℝ e x :=
    ((Y_spatial D w i).differentiable (by simp) x).sub (differentiableAt_const _)
  have he : fderiv ℝ (fun y => Y D w y i) x = fderiv ℝ e x := (fderiv_sub_const _).symm
  have a : direction ∘ e = fun _ => 0 := funext fun y => (Y_components D w y i).1
  have b : metric ∘ e = fun _ => 0 := funext fun y => (Y_components D w y i).2.1
  have c : lapse ∘ e = EuclideanSpace.proj i ∘ D.angularLapse w :=
    funext fun y => (Y_components D w y i).2.2.1
  have d : normal ∘ e = row i ∘ D.angularError w := funext fun y => (Y_components D w y i).2.2.2
  rw [he]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => (state_norm _).trans ?_
  simp only [proj_first _ hd,a,b,c,d,fderiv_const_apply,zero_apply,norm_zero,zero_add,add_mul]
  rw [← proj_first _ ((angular_lapse_smooth D w).differentiable (by simp) x),
    ← proj_first _ ((angular_error_smooth D w).differentiable (by simp) x)]
  exact add_le_add ((PiLp.norm_apply_le _ _).trans (ContinuousLinearMap.le_opNorm _ v))
    ((row_le ..).trans (ContinuousLinearMap.le_opNorm _ v))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def corrected (f : Space → E) (x v u c : Space) :=
  fderiv ℝ (fderiv ℝ f) x v u - fderiv ℝ f x c

theorem corrected_sub (f : Space → E) (a : E) (v u c : Space) :
    corrected (fun y => f y - a) x v u c = corrected f x v u c := by
  have he : fderiv ℝ (fun y => f y - a) = fderiv ℝ f := funext fun _ => fderiv_sub_const a
  rw [corrected,he]
  rfl

theorem corrected_zero (v u c : Space) : corrected (fun _ => (0:E)) x v u c = 0 := by
  simp [corrected]

theorem corrected_Z (v u c : Space) :
    ‖corrected (Z D w) x v u c‖ ≤ ‖corrected D.metricError x v u c‖ +
      ‖corrected (D.graph.a w) x v u c‖ + ‖corrected (D.normalError w) x v u c‖ := by
  rw [← corrected_sub x (Z D w) (State.flat w)]
  have he {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : State →L[ℝ] F) :
      L (corrected (error D w) x v u c) = corrected (L ∘ error D w) x v u c :=
    proj_second L (error_smooth D w).contDiffAt v u c
  refine (state_norm (corrected (error D w) x v u c)).trans ?_
  rw [he,he,he,he,direction_error,metric_error,lapse_error,normal_error_eq,
    corrected_zero,norm_zero,zero_add,corrected_sub]

end Curvature.Initial.SmoothProfile
