import Curvature.Initial.LowBounds.Transport
import Curvature.Initial.LapseRecovery.Vector
import Curvature.Initial.PrefixTilt.SecondBound

/-!
# Lapse, normal and projection on the selected graph

The metric gradient and the normal agree by their defining
pairings. Cartesian covariant derivatives commute with a fixed
orthogonal change of axes, including the second normal jets.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LowBounds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  gradA cartesian scalarGrad Na projection covVector length frame)
open SpatialBounds (partialLength vLength vSharp DqLength NvLength thetaSize firstLength secondLength)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (stripLp stripSup leafLp timeSup mixedLp mixedH magnitude)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {C ε d CL CG : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
local notation "Q" => F.Q w
local notation "R" => euclideanOperator (F.Q w)
local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "N'" => Parabolic.Graph.normal g' f'
local notation "a'" => Continuity.a g' f' dt'
local notation "π'" => projection g' f'
local notation "σ'" => SpatialBounds.Bounds 2 c' (F.Q w) g f' dt' ε d CL CG

variable {z : Label} (hz : z ∈ box 2)

include H he

omit H in
theorem form_rotate (hz : z ∈ box 2) (Y Z : Ambient) :
    form (g (F.X w z)) (R Y) (R Z) = form (g' (Φ f' z)) Y Z := by
  rw [position he hz,← Local.form_rotate]

omit H in
theorem length_rotate (hz : z ∈ box 2) (Y : Ambient) :
    length (g (F.X w z)) (R Y) = length (g' (Φ f' z)) Y := by
  rw [length,length,form_rotate he hz]

theorem lapse_eq (hz : z ∈ box 2) : F.a g w (F.X w z) = a' z :=
  (HorizontalGraph.normal_lapse H he hz).1

theorem normal_eq (hz : z ∈ box 2) : F.N g w (F.X w z) = R (N' z) :=
  (HorizontalGraph.normal_lapse H he hz).2

theorem projection_eq (hz : z ∈ box 2) (V : Ambient) :
    F.projection g w (F.X w z) (R V) = R (π' z V) := by
  rw [Phase.projection,normal_eq H he hz,form_rotate he hz,projection,
    RicciCoordinates.form_symm (H.rotated.local_data.metric_symm _) V,map_sub,map_smul]

omit he in
theorem lapse_within (hz : z ∈ box 2) : DifferentiableWithinAt ℝ a' (box c') z :=
  (H.prefix.smooth_a H.measures.metric H.measures.definite).differentiableOn
    (by simp) _ (Continuity.box_mono H.prefix.le_cap hz)

theorem grad_eq (hz : z ∈ box 2) :
    F.gradScalar g w (F.a g w) (F.X w z) = R (gradA c' g' f' dt' z) :=
  rotate_scalar H he (fun _ hw => lapse_eq H he hw) (lapse_within H hz) hz

theorem q_eq (hz : z ∈ box 2) :
    F.q g w (F.X w z) = Na c' g' f' dt' z := by
  rw [Phase.q,F.nScalar_eq H.prepared.positive,normal_eq H he hz,
    derivative_pull H he (fun _ hw => lapse_eq H he hw) (lapse_within H hz) hz]
  rfl

theorem nq_eq (hz : z ∈ box 2) :
    F.nScalar g w (F.q g w) (F.X w z) = NormalLapseEstimate.Nq c' g' f' dt' z := by
  have hb := (LapseRecovery.Na_within (LapseBridge.chart H) H.prefix hz).differentiableWithinAt (by simp)
  rw [F.nScalar_eq H.prepared.positive,normal_eq H he hz,
    derivative_pull H he (fun _ hw => q_eq H he hw) hb hz]
  rfl

theorem dP_eq (hz : z ∈ box 2) :
    F.dP g w (F.a g w) (F.X w z) = R (vSharp c' g' f' dt' z) := by
  have hx : form (g (F.X w z)) (F.gradScalar g w (F.a g w) (F.X w z))
      (F.N g w (F.X w z)) = F.q g w (F.X w z) :=
    RicciCoordinates.form_symm (H.prepared.metric_symm _) _ _
  rw [Phase.dP,Phase.projection,hx,q_eq H he hz,normal_eq H he hz,grad_eq H he hz,
    vSharp,map_sub,map_smul]

theorem grad_derivative (hz : z ∈ box 2) (V : Ambient) :
    F.vectorD g w (F.gradScalar g w (F.a g w)) (F.X w z) (R V) =
      R (covVector c' g' f' dt' (gradA c' g' f' dt') z V) :=
  rotate_vector H he (fun _ hw => grad_eq H he hw)
    (Propagation.grad_within H.prefix H.rotated.local_data hz) hz V

theorem vector_derivative (hz : z ∈ box 2) (V : Ambient) :
    F.vectorD g w (F.dP g w (F.a g w)) (F.X w z) (R V) =
      R (covVector c' g' f' dt' (vSharp c' g' f' dt') z V) :=
  rotate_vector H he (fun _ hw => dP_eq H he hw)
    (LapseRecovery.vector_within (LapseBridge.chart H) H.prefix hz) hz V

theorem first_eq (hz : z ∈ box 2) (V : Ambient) :
    F.vectorD g w (F.N g w) (F.X w z) (R V) = R (SpatialBounds.firstN c' g' f' dt' z V) :=
  rotate_vector H he (B := N') (fun _ hw => normal_eq H he hw)
    ((H.prefix.smooth_normal H.measures.metric H.measures.definite).differentiableOn (by simp)
      _ (Continuity.box_mono H.prefix.le_cap hz)) hz V

theorem second_eq (hz : z ∈ box 2) (V Y : Ambient) :
    F.vectorDD g w (F.N g w) (F.X w z) (R V) (R Y) =
      R (SpatialBounds.secondN c' g' f' dt' z V Y) := by
  have hh := rotate_vector H he
    (A := fun x => F.vectorD g w (F.N g w) x (R Y)) (fun _ hw => first_eq H he hw Y)
    (PrefixTilt.Model.first_within (LapseBridge.chart H) H.prefix hz Y) hz V
  rw [Phase.vectorDD,hh,rotate_christ H he hz,first_eq H he hz,SpatialBounds.secondN,map_sub]

theorem theta_eq (hz : z ∈ box 2) (V Y : Ambient) :
    F.theta g w (F.X w z) (R V) (R Y) = Continuity.thetaExt c' g' f' dt' z V Y := by
  rw [Phase.theta,Phase.vectorDP,projection_eq H he hz,projection_eq H he hz,first_eq H he hz,
    form_rotate he hz]
  rfl

end Curvature.Initial.LowBounds
