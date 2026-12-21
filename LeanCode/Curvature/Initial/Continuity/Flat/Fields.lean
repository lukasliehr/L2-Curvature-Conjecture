import Curvature.Initial.Continuity.Flat.Basic
import Curvature.Initial.Continuity.Geometry

/-!
# Vanishing of the incoming geometric derivatives

Lemma 45.4, `st:initial-cont:flat-start`. A constant field on the
closed collar has zero differential there. At the two faces this
uses the unique differential within the smaller, nondegenerate
collar, even if the field is defined on a larger parent interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Continuity.Flat
open Parabolic.Graph
open RicciCoordinates (form grad)
open Sobolev (axis)

variable {c : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}

theorem cartesian_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Label → E} {u : E} (hc : -1 ≤ c) (hw : w ∈ box (-1)) (h : ∀ z ∈ box (-1), F z = u)
    (v : Ambient) : cartesian c f dt F v w = 0 := by
  have he : fderivWithin ℝ F (box c) w = 0 := by
    by_cases hd : DifferentiableWithinAt ℝ F (box c) w
    · have h₁ := (hd.hasFDerivWithinAt.mono (box_mono hc)).fderivWithin
        (box_unique (by norm_num : (-2:ℝ) < -1) w hw)
      have heq : EqOn F (fun _ => u) (box (-1)) := fun z hz => h z hz
      rw [← h₁,fderivWithin_congr heq (heq hw),fderivWithin_const_apply]
    exact fderivWithin_zero_of_not_differentiableWithinAt hd
  rw [cartesian,he,zero_apply]

theorem scalar_flat (G : Chart.Form Plane) (y : Plane) :
    Chart.scalarCurvature (fun _ => G) y = 0 := by
  have hΓ : Chart.christoffel (fun _ => G) = fun _ => 0 := by
    funext x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hz : Chart.koszul (fderiv ℝ (fun _ => G) x) u v = 0 := by
      ext w
      simp [Chart.koszul_apply]
    rw [Chart.christoffel_apply,hz,map_zero]
    rfl
  have hR : Chart.ricci (fun _ => G) y = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hz : Chart.ricciEnd (fun _ => G) y u v = 0 := by
      ext w
      simp [Chart.ricciEnd_apply,hΓ,Chart.curvatureOp_apply]
    rw [Chart.ricci_apply,hz]
    simp
  rw [Chart.scalarCurvature,hR]
  simp

structure Collar (g k : Field) (f dt : Label → ℝ) : Prop where
  data : Local.Prepared 1 g k
  height : ∀ s ∈ times (-1), ∀ y, f (s,y) = s
  speed : ∀ w ∈ box (-1), dt w = 1

namespace Collar
variable (H : Collar g k f dt)
include H

theorem unit_normal (hw : w ∈ box (-1)) : Parabolic.Graph.normal g f w = axis (Fin.last 2) :=
  normal_axis H.data hw.1.2 (H.height _ hw.1) _

theorem unit_lapse (hw : w ∈ box (-1)) : a g f dt w = 1 := by
  have hw' : weight g f w = 1 := weight_one H.data hw.1.2 (H.height _ hw.1) _
  rw [a,H.speed w hw,hw',div_one]

theorem euclidean (hw : w ∈ box (-1)) : g (Φ f w) = 1 := by
  rw [show Φ f w = point w.2 w.1 from position (H.height _ hw.1) _]
  exact (H.data.exterior_closed _ (lower hw.1.2 w.2)).1

theorem connection_zero (hw : w ∈ box (-1)) (u v : Ambient) : christ g f w u v = 0 := by
  have hd : grad g (Φ f w) = 0 := by
    rw [show Φ f w = point w.2 w.1 from position (H.height _ hw.1) _]
    exact grad_zero H.data (lower hw.1.2 w.2)
  rw [christ,hd]
  ext i
  simp [connection,RicciCoordinates.G,RicciCoordinates.L]

theorem gauss_zero (hw : w ∈ box (-1)) : gauss g f w = 0 := by
  have he : (fun y => form (metric g f (w.1,y))) = fun _ => form 1 :=
    funext fun y => congrArg form (metric_one H.data hw.1.2 (H.height _ hw.1) y)
  rw [gauss,he,scalar_flat,mul_zero]

theorem grad_zero (hc : -1 ≤ c) (hw : w ∈ box (-1)) : gradA c g f dt w = 0 := by
  have hh (i : Fin 3) : cartesian c f dt (a g f dt) (axis i) w = 0 :=
    cartesian_const hc hw (fun _ hz => H.unit_lapse hz) _
  rw [gradA,scalarGrad]
  convert map_zero (euclideanOperator (g (Φ f w))⁻¹) using 2
  exact PiLp.ext hh

theorem theta_zero (hc : -1 ≤ c) (hw : w ∈ box (-1)) (u v : Ambient) :
    thetaExt c g f dt w u v = 0 := by
  rw [thetaExt,covVector,cartesian_const hc hw (fun _ hz => H.unit_normal hz),
    H.connection_zero hw,add_zero,map_zero,zero_apply]

theorem grad_length (hc : -1 ≤ c) (hw : w ∈ box (-1)) : gradLength c g f dt w = 0 := by
  simp [gradLength,H.grad_zero hc hw,length]

theorem tangent_length (hc : -1 ≤ c) (hw : w ∈ box (-1)) : tangentLength c g f dt w = 0 := by
  have hh (v : Ambient) : tangentDerivative c g f dt (gradA c g f dt) w v = 0 := by
    rw [tangentDerivative,covVector,cartesian_const hc hw (fun _ hz => H.grad_zero hc hz),
      H.connection_zero hw,add_zero]
  simp [tangentLength,hh,length]

theorem theta_length (hc : -1 ≤ c) (hw : w ∈ box (-1)) : thetaLength c g f dt w = 0 := by
  have hh (u v z : Ambient) : derivativeTheta c g f dt w u v z = 0 := by
    rw [derivativeTheta,cartesian_const hc hw (fun _ hr => H.theta_zero hc hr v z),
      H.theta_zero hc hw,H.theta_zero hc hw,add_zero,sub_zero]
  simp [thetaLength,norm₃,hh]

end Collar
end Curvature.Initial.Continuity.Flat
