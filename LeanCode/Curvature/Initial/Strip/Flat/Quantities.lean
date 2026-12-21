import Curvature.Initial.Strip.Flat.Basic
import Curvature.Initial.SpatialBounds

/-!
# The constant geometric fields and their derivatives

The affine solution of `st:PI-regx:forced-strip:theorem` has constant
normal and lapse on the entire product. Hence all Cartesian
derivatives vanish on the original interval, on every closed prefix
and for any parent interval used to evaluate a one-sided jet.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Strip.Flat
open Parabolic
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Sobolev (axis)
open Continuity (a cartesian christ projection gradA Na scalarGrad covVector thetaExt
  tangentDerivative derivativeTheta gradLength tangentLength thetaLength gauss)
open SpatialBounds (thetaSize vSharp vLength DqLength NvLength)

variable (c : ℝ)
local notation "time" => (Prod.fst : Label → ℝ)
local notation "unit" => (fun _ : Label => (1:ℝ))

theorem cartesian_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V) (v : Ambient) (w : Label) : cartesian c time unit (fun _ => e) v w = 0 := by
  rw [cartesian,fderivWithin_const_apply,zero_apply]

theorem lapse_const : a I time unit = unit := funext lapse_one

theorem normal_const : Graph.normal I time = fun _ => axis (Fin.last 2) := funext normal_axis

theorem scalar_grad_const (r : ℝ) (w : Label) : scalarGrad c I time unit (fun _ => r) w = 0 := by
  rw [scalarGrad]
  convert map_zero (euclideanOperator (I (Φ time w))⁻¹) using 2
  exact PiLp.ext fun _ => cartesian_const c _ _ _

theorem cov_const (u : Ambient) (w : Label) (v : Ambient) :
    covVector c I time unit (fun _ => u) w v = 0 := by
  rw [covVector,cartesian_const,christ_zero,add_zero]

theorem theta_zero (w : Label) (u v : Ambient) : thetaExt c I time unit w u v = 0 := by
  rw [thetaExt,normal_const,cov_const,map_zero,zero_apply]

theorem second_zero (w : Label) : Graph.theta I time w = 0 := by
  ext i j
  change RicciCoordinates.form _ (Graph.nabla I time i (Graph.normal I time) w)
    (Parabolic.Graph.X (Graph.slope time w) j) = 0
  have he : Graph.spatial i (fun _ : Label => axis (Fin.last 2)) w = 0 := by
    simp [Graph.spatial,lineDeriv]
  rw [normal_const,Graph.nabla,he]
  change RicciCoordinates.form _ (0 + christ I time w _ _) _ = 0
  rw [christ_zero,add_zero,map_zero,zero_apply]

theorem gauss_zero (w : Label) : gauss I time w = 0 := by
  have he : (fun y => RicciCoordinates.form (Graph.metric I time (w.1,y))) =
      fun _ => RicciCoordinates.form 1 := funext fun _ => congrArg RicciCoordinates.form (metric_one _)
  rw [gauss,he,Continuity.Flat.scalar_flat,mul_zero]

theorem gradA_zero (w : Label) : gradA c I time unit w = 0 := by
  rw [gradA,lapse_const,scalar_grad_const]

theorem Na_zero (w : Label) : Na c I time unit w = 0 := by
  rw [Na,lapse_const,cartesian_const]

theorem vSharp_zero (w : Label) : vSharp c I time unit w = 0 := by
  rw [vSharp,gradA_zero,Na_zero,zero_smul,sub_zero]

theorem grad_length_zero (w : Label) : gradLength c I time unit w = 0 := by
  simp [gradLength,gradA_zero,Continuity.length]

theorem tangent_length_zero (w : Label) : tangentLength c I time unit w = 0 := by
  have he : gradA c I time unit = fun _ => 0 := funext (gradA_zero c)
  simp [tangentLength,tangentDerivative,he,cov_const,Continuity.length]

theorem derivative_theta_zero (w : Label) (u v z : Ambient) :
    derivativeTheta c I time unit w u v z = 0 := by
  have he : (fun r => thetaExt c I time unit r v z) = fun _ => 0 :=
    funext fun r => theta_zero c r v z
  rw [derivativeTheta,he,cartesian_const,theta_zero,theta_zero,add_zero,sub_zero]

theorem theta_length_zero (w : Label) : thetaLength c I time unit w = 0 := by
  simp [thetaLength,Continuity.norm₃,derivative_theta_zero]

theorem theta_size_zero (w : Label) : thetaSize c I time unit w = 0 := by
  simp [thetaSize,Continuity.norm₂,theta_zero]

theorem v_length_zero (w : Label) : vLength c I time unit w = 0 := by
  simp [vLength,vSharp_zero,Continuity.length]

theorem Nv_length_zero (w : Label) : NvLength c I time unit w = 0 := by
  have he : vSharp c I time unit = fun _ => 0 := funext (vSharp_zero c)
  simp [NvLength,he,cov_const,Continuity.length]

theorem Dq_length_zero (w : Label) : DqLength c I time unit w = 0 := by
  have he : Na c I time unit = fun _ => 0 := funext (Na_zero c)
  simp [DqLength,he,scalar_grad_const,projection,Continuity.length]

end Curvature.Initial.Strip.Flat
