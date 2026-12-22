import Curvature.Initial.LowBounds.Length
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Normal
import Curvature.Initial.ForcedStrip.VectorTrace.Geometry.Tensor

/-!
# Transporting the extended second form

Apply the Cartesian connection in both covariant slots. Evaluate
the result on fixed ambient vectors before changing frames. This
keeps the metric square sums in all three derivative slots.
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

open ForcedStrip
open ForcedStrip (AmbientTensor)
open ForcedStrip.VectorTrace (covTwo covTwoL covTwo_tensorD sharp_pair)
open ForcedStrip.VectorTrace.Elliptic (covTwo_sq covTwo_theta frame_sq tensorLinear)
open Continuity (norm₂ norm₃)
open Continuity.GeometricRotation (sum_frame bilinear)

theorem tensor_length {G : Mat 3} (hp : G.PosDef) (T : AmbientTensor 0 2) :
    Norms.length G T = norm₂ G (fun u v => covTwo T u v) := by
  rw [← Real.sqrt_sq (Norms.length_nonneg G T),covTwo_sq hp,norm₂]
  simp_rw [← frame_sq hp,sharp_pair hp]

theorem tensor_sum {G Q : Mat 3} (hp : G.PosDef) (hq : Qᵀ * Q = 1)
    (L : Ambient →L[ℝ] AmbientTensor 0 2) :
    (∑ i, Norms.length G (L (frame G i)) ^ 2) =
      ∑ i, Norms.length G (L (euclideanOperator Q (frame (Qᵀ*G*Q) i))) ^ 2 := by
  let A (i j : Fin 3) : Ambient →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (frame G j)).comp
      ((ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) (frame G i)).comp (covTwoL.comp L))
  have he (v : Ambient) : Norms.length G (L v)^2 = ∑ i, ∑ j, A i j v ^ 2 := by
    rw [tensor_length hp,norm₂,Real.sq_sqrt (by positivity)]
    rfl
  simp_rw [he]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j =>
    ∑ k, A j k (euclideanOperator Q (frame (Qᵀ*G*Q) i)) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i k =>
    A j k (euclideanOperator Q (frame (Qᵀ*G*Q) i)) ^ 2)]
  exact Finset.sum_congr rfl fun k _ => (sum_frame hq hp (A j k)).symm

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
local notation "T" => F.thetaArray g w

include H he

theorem theta_length (hz : z ∈ box 2) :
    magnitude g T (F.X w z) = thetaSize c' g' f' dt' z := by
  let x := F.X w z
  have heq : g' (Φ f' z) = (Q)ᵀ * g x * Q := by unfold x; rw [position he hz]; rfl
  rw [magnitude,tensor_length (H.prepared.positive _),covTwo_theta,thetaSize,heq,
    ← bilinear (F.orthogonal w) (H.prepared.positive _) (F.thetaForm g w x)]
  exact congrArg (norm₂ _) (funext fun Y => funext fun V => theta_eq H he hz Y V)

theorem theta_diff (hz : z ∈ box 2) :
    DifferentiableWithinAt ℝ T (F.S w) (F.X w z) := by
  apply (differentiableWithinAt_piLp 2).mpr
  intro i
  obtain ⟨Y,hY⟩ := (Local.iso (F.orthogonal w)).surjective (axis (i.2 0))
  obtain ⟨Z,hZ⟩ := (Local.iso (F.orthogonal w)).surjective (axis (i.2 1))
  change DifferentiableWithinAt ℝ (fun x => F.theta g w x (axis (i.2 0)) (axis (i.2 1))) _ _
  rw [← hY,← hZ]
  exact differentiable_pull H he (fun _ hw => theta_eq H he hw Y Z)
    (Propagation.shape_within H.prefix H.rotated.local_data hz Y Z) hz

theorem theta_D (hz : z ∈ box 2) (V Y Z : Ambient) :
    covTwo (F.tensorD g w T (F.X w z) (R V)) (R Y) (R Z) =
      Continuity.derivativeTheta c' g' f' dt' z V Y Z := by
  let L : AmbientTensor 0 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (R Z)).comp
      ((ContinuousLinearMap.apply ℝ (Ambient →L[ℝ] ℝ) (R Y)).comp covTwoL)
  have ht (x : Ambient) : L (T x) = F.theta g w x (R Y) (R Z) := by
    change covTwo (T x) _ _ = _
    rw [covTwo_theta]
    rfl
  have hh := (L.hasFDerivAt.comp_hasFDerivWithinAt _ (theta_diff H he hz).hasFDerivWithinAt)
    |>.fderivWithin (F.unique w _ (F.mem w hz))
  have hg := derivative_pull H he (A := L ∘ T)
    (fun t hw => (ht _).trans (theta_eq H he hw Y Z))
    (Propagation.shape_within H.prefix H.rotated.local_data hz Y Z) hz V
  rw [hh] at hg
  rw [covTwo_tensorD,covTwo_theta,rotate_christ H he hz,rotate_christ H he hz,
    Phase.thetaForm_apply,Phase.thetaForm_apply,theta_eq H he hz,theta_eq H he hz,
    Continuity.derivativeTheta,sub_add_eq_sub_sub]
  exact congrArg (fun r => r - _ - _) hg

theorem theta_D_length (hz : z ∈ box 2) :
    F.tensorDLength g w T (F.X w z) = thetaLength c' g' f' dt' z := by
  let x := F.X w z
  let L := (tensorLinear F g w T x).toContinuousLinearMap
  have heq : g' (Φ f' z) = (Q)ᵀ * g x * Q := by unfold x; rw [position he hz]; rfl
  change √(∑ i, Norms.length (g x) (L (frame (g x) i))^2) = _
  rw [tensor_sum (H.prepared.positive x) (F.orthogonal w),← heq,thetaLength,norm₃]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  let Y := frame (g' (Φ f' z)) i
  have hh : Norms.length (g x) (L (R Y)) =
      norm₂ (g' (Φ f' z)) (Continuity.derivativeTheta c' g' f' dt' z Y) := by
    rw [tensor_length (H.prepared.positive _),heq,
      ← bilinear (F.orthogonal w) (H.prepared.positive x) (covTwo (L (R Y)))]
    exact congrArg (norm₂ _) (funext fun V => funext fun Z => theta_D H he hz Y V Z)
  rw [hh,norm₂,Real.sq_sqrt (by positivity)]

end Curvature.Initial.LowBounds
