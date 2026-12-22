import Curvature.Initial.StripTraces.Volume
import Curvature.Initial.StripTraces.Coordinates
import Curvature.Initial.HorizontalCalculus.Costs
import Curvature.Initial.StripTensor.Ordinary

/-!
# One trace constant for the prescribed tensor types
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

open HorizontalCalculus.Costs (all member)

def cost (C : ℝ) (i : ℕ × ℕ) := count i.1 i.2 * tensorCost 1 i.1 i.2 C

def constant (R : Types) (C : ℝ) := all R (cost C)

theorem bound {R : Types} (C : ℝ) (hi : (r,t) ∈ R.members) :
    tensorCost 1 r t C ≤ cost C (r,t) ∧ cost C (r,t) ≤ constant R C :=
  ⟨le_mul_of_one_le_left (zero_le_one.trans (FirstOrder.tensorCost_one ..))
    (HorizontalTensor.count_one r t),member hi _⟩

theorem constant_one (R : Types) (C : ℝ) : 1 ≤ constant R C :=
  (FirstOrder.tensorCost_one ..).trans ((bound C R.scalar).1.trans (bound C R.scalar).2)

variable (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "U" => rotateField (F.Q w) T

include H he

theorem rotated (hT : Regular (F.S w) T) :
    FirstOrder.Result 2 g' f' (entry U) (FirstOrder.Tensor.size g' U)
      (derivSize 2 g' f' U) ε (tensorCost 1 r t C) :=
  FirstOrder.first_order H.measures H.compact H.constant H.positive.le
    H.prepared.unit_size H.derivative_bound U (StripTensor.smooth H he hT)

end Curvature.Initial.StripTraces
