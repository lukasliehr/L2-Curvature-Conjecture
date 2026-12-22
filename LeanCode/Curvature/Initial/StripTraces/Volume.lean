import Curvature.Initial.StripTensor.Basic
import Curvature.Initial.StripParabolic.Transport
import Curvature.Initial.Incoming.Trace
import Curvature.Initial.ForcedStrip.Norms.Representative
import Curvature.Initial.ForcedStrip.Volume.Chart

/-!
# Rotating the whole strip, including its endpoint leaves
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.StripTraces
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open RicciCoordinates (Mat)
open Local (rotate)
open Continuity (times box region dV)
open ForcedStrip
open ForcedStrip (Slot)
open ForcedStrip.Norms (leafH components componentsH count stripLp timeSup)
open FirstOrder (Trace tensorCost traceSize stripVolume)
open FirstOrder.Tensor (entry derivSize)
open StripTensor (rotateField)
open StripParabolic.Transport (position)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    {r t : ℕ} {T : Ambient → AmbientTensor r t}

open Continuity.GeometricRotation (axes volume_map)

variable (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "U" => rotateField (F.Q w) T

include H he

theorem transfer (p : ℝ≥0∞) {A B : Ambient → ℝ}
    (hb : ∀ x ∈ region 2 f', B x = A (euclideanOperator (F.Q w) x)) :
    eLpNorm B p (stripVolume 2 g' f') = stripLp F g w p A := by
  let L := axes (F.orthogonal w)
  have he' : region 2 (F.f w) = region 2 f' := by
    refine Set.EqOn.image_eq ?_
    intro z hz
    rw [Φ,Φ,he hz]
  have hv := (volume_map (F.orthogonal w) g).restrict_image_emb L.measurableEmbedding
    (region 2 f')
  rw [stripLp,ForcedStrip.Volume.image,he',← Transport.norm hv p A]
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (μ := dV g') H.prefix.closed_region.measurableSet] with x hx
  exact hb x hx

end Curvature.Initial.StripTraces
