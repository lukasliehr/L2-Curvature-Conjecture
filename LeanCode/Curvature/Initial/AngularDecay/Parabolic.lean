import Curvature.Initial.AngularDecay.Result
import Curvature.Initial.StripParabolic

/-!
# Parabolic estimates for the three angular scalars

Use the fixed Cartesian fields and the actual graph on the strip.
The order for the normal derivative is the lowest one, and the
incoming value is tested on the entire incoming plane.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Local (rotate)
open Continuity (Incoming)

theorem parabolic {C ε D : ℝ} {S : WithTop ℝ}
    {u : Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 D)
    (hsmall : D^2 * ε ≤ StripParabolic.smallness C)
    (he : EqOn (F.f w) u.solution.f (box 2)) (hs : S2 F)
    (B : ArcChart F w d) {CL : ℝ} (hc : StripParabolic.constant C ≤ CL) :
    F.ParabolicBound w g CL 0 (F.v w g d) ∧
    F.ParabolicBound w g CL (-3/2) (F.r w g d) ∧
    F.ParabolicBound w g CL (-1/2) (F.secondLapse w g d) := by
  have hh {φ : Ambient → ℝ} {b : ℝ} (hφ : B.Fixed φ 0)
      (hb : b ∈ ({0,-3/2,-1/2} : Set ℝ)) : F.ParabolicBound w g CL b φ := by
    intro hz hf
    exact (StripParabolic.strip H hsmall he hs (hφ.smooth.differentiableOn (by simp))
      hφ.rapid.data (StripParabolic.order_of_mem hb) hz hf).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)
  have hg := H.prepared.toData
  exact ⟨hh (B.v hg hs) (by simp),hh ((B.v hg hs).nScalar hg hs) (by simp),
    hh (B.secondLapse hg hs) (by simp)⟩

end Curvature.Initial.AngularDecay
