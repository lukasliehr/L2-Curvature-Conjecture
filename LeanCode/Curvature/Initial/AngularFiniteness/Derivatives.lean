import Curvature.Initial.AngularFiniteness.Metric
import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Derivative
import Curvature.Initial.ForcedStrip.Levels.Joint

/-!
# Covariant derivatives in item (Q)

Use linearity in the direction before applying the rapid bounds.
The left projection in the second tensor derivative is already
the identity on the tangent frame.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.AngularFiniteness
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box dV)
open ForcedStrip (Phase Direction S2 AmbientTensor)
open ForcedStrip.Norms (leafH mixedH horizontal mixedComponents componentsH
  timeLp timeSup timeMeasure stripLp stripSup)
open Sobolev (axis)
open RicciCoordinates (Mat form)
open AngularDecay (Rapid)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Continuity (Prepared length frame)
open ForcedStrip.VectorTrace.Elliptic (tensorLinear)

variable {C ε : ℝ} {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (hp : Prepared C ε g k)

include hp

theorem derivative {T : Ambient → AmbientTensor 0 2}
    (h : ∀ v, Rapid F w (fun x => F.tensorD g w T x v)) :
    Decay F w (F.tensorDLength g w T) := by
  refine Decay.sqrt_sum (U := fun i =>
    Phase.tensorLength g (fun x => F.tensorD g w T x (frame (g x) i))) (fun i => ?_)
  exact tensor_decay hp (Decay.apply (F.tensorD g w T) (fun x => frame (g x) i)
    (fun j => decay (h (axis j))) (fun x _ => ⟨tensorLinear F g w T x,fun _ => rfl⟩)
    (fun x _ => frame_le hp x i))

theorem projected (hF : S2 F) {T : Ambient → AmbientTensor 0 2}
    (h : ∀ v, Rapid F w (fun x => F.tensorDP g w T x v)) :
    Decay F w (F.tensorPLength g w T) := by
  refine Decay.sqrt_sum (U := fun i =>
    Phase.tensorLength g (fun x => F.tensorD g w T x (F.leafFrame g w x i))) (fun i => ?_)
  refine tensor_decay hp ?_
  have hd := Decay.apply (F.tensorDP g w T) (fun x => F.leafFrame g w x i)
    (fun j => decay (h (axis j))) (fun x _ =>
      ⟨(tensorLinear F g w T x).comp (F.projectionCLM g w x).toLinearMap,fun _ => rfl⟩)
    (fun x hx => leaf_le hp F w x hx i)
  refine hd.dominated zero_le_one fun x hx => ?_
  rw [Phase.tensorDP,F.projection_fixed w hp.positive hF hx _ (F.frame_du w g hF hx i),one_mul]

theorem vectorPP {A : Ambient → Ambient}
    (h : ∀ u v, Rapid F w (fun x => F.vectorPP g w A x u v))
    (hm : ∀ x ∈ F.S w, ∃ M : Ambient →L[ℝ] Ambient →L[ℝ] Ambient,
      ∀ u v, M u v = F.vectorPP g w A x u v) :
    Decay F w (F.vectorPPLength g w A) := by
  let U := fun i j x => length (g x)
    (F.vectorPP g w A x (F.leafFrame g w x i) (F.leafFrame g w x j))
  have hu (i j) : Decay F w (U i j) :=
    length_decay hp (Decay.pair (F.vectorPP g w A)
      (fun x => F.leafFrame g w x i) (fun x => F.leafFrame g w x j)
      (fun i j => decay (h (axis i) (axis j))) hm
      (fun x hx => leaf_le hp F w x hx i) (fun x hx => leaf_le hp F w x hx j))
  have he : F.vectorPPLength g w A = fun x => √(∑ i, √(∑ j, U i j x ^ 2)^2) := by
    funext x
    simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rfl
  rw [he]
  exact Decay.sqrt_sum (U := fun i x => √(∑ j, U i j x ^ 2))
    (fun i => Decay.sqrt_sum (U := U i) (hu i))

end Curvature.Initial.AngularFiniteness
