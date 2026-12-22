import Curvature.Initial.LowBounds.Fields
import Curvature.Initial.HorizontalDerivatives.Hessian.Trace
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Norm

/-!
# Vector lengths and the second derivative of the normal

Every differentiated argument transforms by the same rotation.
Resolve each output vector in the metric frame and use Parseval
one input slot at a time.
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

open Continuity.GeometricRotation (sum_frame)
open ForcedStrip.VectorTrace.Elliptic (frame_sq)
open ForcedStrip.LapseMultipliers (length_sq)
open SpatialBounds (firstN secondN)

theorem frame_sum {G Q : Mat 3} (hp : G.PosDef) (hQ : Qᵀ * Q = 1)
    (L : Ambient →L[ℝ] Ambient) :
    (∑ i, length G (L (frame G i)) ^ 2) =
      ∑ i, length G (L (euclideanOperator Q (frame (Qᵀ*G*Q) i))) ^ 2 := by
  simp_rw [← frame_sq hp]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j =>
    form G (L (euclideanOperator Q (frame (Qᵀ*G*Q) i))) (frame G j)^2)]
  exact Finset.sum_congr rfl fun j _ =>
    (sum_frame hQ hp (((form G).flip (frame G j)).comp L)).symm

theorem two_sum {G Q : Mat 3} (hp : G.PosDef) (hQ : Qᵀ * Q = 1)
    (L : Ambient →L[ℝ] Ambient →L[ℝ] Ambient) :
    (∑ i, ∑ j, length G (L (frame G i) (frame G j)) ^ 2) =
      ∑ i, ∑ j, length G (L (euclideanOperator Q (frame (Qᵀ*G*Q) i))
        (euclideanOperator Q (frame (Qᵀ*G*Q) j))) ^ 2 := by
  let e := fun i => euclideanOperator Q (frame (Qᵀ*G*Q) i)
  refine Eq.trans (b := ∑ i, ∑ j, length G (L (frame G i) (e j)) ^ 2)
    (Finset.sum_congr rfl fun i _ => frame_sum hp hQ _) ?_
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j => length G (L (e i) (e j)) ^ 2)]
  exact Finset.sum_congr rfl fun j _ => frame_sum hp hQ (L.flip (e j))

def secondMap (c : ℝ) (g : Field) (f : Label → ℝ) (x : Ambient) :
    Ambient →L[ℝ] Ambient →L[ℝ] Ambient :=
  let L := Propagation.normalDerivative c g f
  let Λ := Chart.christoffel (field g) x
  fderiv ℝ L x + Λ.bilinearComp (ContinuousLinearMap.id ℝ Ambient) (L x) -
    (ContinuousLinearMap.compL ℝ Ambient Ambient Ambient (L x)).comp Λ

theorem secondMap_apply (c : ℝ) (g : Field) (f : Label → ℝ) (x Y Z : Ambient) :
    secondMap c g f x Y Z = PrefixTilt.Model.two c g f x Y Z := rfl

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
include H he hz

theorem first_length :
    F.vectorDLength g w (F.N g w) (F.X w z) = firstLength c' g' f' dt' z := by
  let L := F.vectorDCLM g w (F.X w z) (F.N g w)
  have heq : g' (Φ f' z) = (Q)ᵀ * g (F.X w z) * Q := by rw [position he hz]; rfl
  change √(∑ i, length (g (F.X w z)) (L (frame (g (F.X w z)) i)) ^ 2) = _
  rw [frame_sum (H.prepared.positive _) (F.orthogonal w),← heq]
  simp only [L,Phase.vectorDCLM_apply,first_eq H he hz,length_rotate he hz]
  rfl

theorem second_length :
    F.vectorDDLength g w (F.N g w) (F.X w z) = secondLength c' g' f' dt' z := by
  let L := Local.iso (F.orthogonal w)
  let A := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let B := secondMap (LapseBridge.c H) g' (LapseBridge.f H) (Φ f' z)
  let G := g (F.X w z)
  let T := (ContinuousLinearMap.compL ℝ Ambient Ambient Ambient R).comp (B.bilinearComp A A)
  have ht (v t : Ambient) : T (R v) (R t) = R (secondN c' g' f' dt' z v t) := by
    change R (B (L.symm (L v)) (L.symm (L t))) = _
    rw [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.symm_apply_apply,
      PrefixTilt.Model.second_at (LapseBridge.chart H) H.prefix hz]
    rfl
  have hc (v t : Ambient) : F.vectorDD g w (F.N g w) (F.X w z) v t = T v t := by
    obtain ⟨v,rfl⟩ := L.surjective v
    obtain ⟨t,rfl⟩ := L.surjective t
    exact (second_eq H he hz v t).trans (ht v t).symm
  have heq : g' (Φ f' z) = (Q)ᵀ * G * Q := by unfold G; rw [position he hz]; rfl
  rw [Phase.vectorDDLength]
  simp_rw [hc]
  rw [two_sum (show G.PosDef from H.prepared.positive _) (F.orthogonal w),← heq]
  simp only [G,ht,length_rotate he hz]
  rfl

theorem grad_length :
    Low.vectorSize g (F.gradScalar g w (F.a g w)) (F.X w z) = gradLength c' g' f' dt' z := by
  rw [Low.vectorSize,grad_eq H he hz,length_rotate he hz]
  rfl

theorem v_length :
    Low.vectorSize g (F.dP g w (F.a g w)) (F.X w z) = vLength c' g' f' dt' z := by
  rw [Low.vectorSize,dP_eq H he hz,length_rotate he hz]
  rfl

theorem Nv_length :
    Low.vectorSize g (F.vectorN g w (F.dP g w (F.a g w))) (F.X w z) = NvLength c' g' f' dt' z := by
  rw [Low.vectorSize,Phase.vectorN,normal_eq H he hz,vector_derivative H he hz,length_rotate he hz]
  rfl

theorem dq_length :
    Low.vectorSize g (F.dP g w (F.q g w)) (F.X w z) = DqLength c' g' f' dt' z := by
  have hb := (LapseRecovery.Na_within (LapseBridge.chart H) H.prefix hz).differentiableWithinAt (by simp)
  rw [Low.vectorSize,Phase.dP,rotate_scalar H he (fun _ hw => q_eq H he hw) hb hz,
    projection_eq H he hz,length_rotate he hz]
  rfl

end Curvature.Initial.LowBounds
