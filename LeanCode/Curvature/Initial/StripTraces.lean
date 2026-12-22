import Curvature.Initial.StripTraces.Rank
import Curvature.Initial.StripTensorLength

/-!
# Trace and incoming estimates on the physical strip, (P4) and (P5)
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

variable (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "U" => rotateField (F.Q w) T

variable {R : Types} {CL : ℝ} (hc : constant R C ≤ CL) (hi : (r,t) ∈ R.members)
    (hT : Regular (F.S w) T) (hf : F.energy g w T < ⊤)

include H he

theorem energy (hT : Regular (F.S w) T) :
    FirstOrder.energy 2 g' f' (FirstOrder.Tensor.size g' U) (derivSize 2 g' f' U) =
      F.energy g w T :=
  congrArg₂ (· + ·) (transfer H he 2 (fun x _ => StripTensorLength.size H T x))
    (transfer H he 2 (fun _ hx => StripTensorLength.derivSize H he hT hx))

include hc hi hT hf

theorem trace : F.traceNorm w T ≤ ENNReal.ofReal CL * F.energy g w T := by
  obtain ⟨z,hz,hb⟩ := (rotated H he hT).bound ((energy H he hT).trans_lt hf)
  rw [energy H he hT] at hb
  have hh : traceSize z ≤ ENNReal.ofReal (tensorCost 1 r t C) * F.energy g w T :=
    le_add_self.trans hb
  refine (change_trace he hz).trans ((mul_le_mul_right hh _).trans ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (zero_le_one.trans (HorizontalTensor.count_one r t))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((bound C hi).2.trans hc)) _

theorem zero : (∀ x ∈ F.P w (-2), T x = 0) →
    F.tensorNorm g w 2 T ≤ ENNReal.ofReal CL * F.derivativeNorm g w T := by
  intro hz
  have hd : F.derivativeNorm g w T < ⊤ := le_add_self.trans_lt hf
  have hD := transfer H he 2 (B := derivSize 2 g' f' U) (A := F.tensorDLength g w T)
    (fun _ hx => StripTensorLength.derivSize H he hT hx)
  obtain ⟨z,_,hv⟩ := (rotated H he hT).vanishing (incoming he hz) (hD.trans_lt hd)
  rw [energy H he hT,hD] at hv
  have hl := (bound C hi).1.trans ((bound C hi).2.trans hc)
  exact le_self_add.trans ((le_add_self.trans hv).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _))

omit H he hi hT hf in
theorem traces
    (h : ∀ w, ∃ (S : WithTop ℝ) (u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S),
      TrialPrefix C ε g k (F.Q w) u 2 d ∧ EqOn (F.f w) u.solution.f (box 2)) :
    Traces R CL g F := by
  constructor
  · intro w r t hi T hT hf
    obtain ⟨_,u,H,he⟩ := h w
    exact trace H he hc hi hT hf
  · intro w r t hi T hT hf
    obtain ⟨_,u,H,he⟩ := h w
    exact zero H he hc hi hT hf

end Curvature.Initial.StripTraces
