import Curvature.Initial.TrialPrefix
import Curvature.Initial.ForcedStrip.Norms.Basic

/-!
# Incoming estimates for a trial prefix

For `st:fd067-2:incoming`, the level suprema include both endpoints.
The component traces use the rotated Cartesian axes and horizontal
Lebesgue Fourier norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

structure Result (b c d ε : ℝ) (g k : Field) (f dt : Label → ℝ) (A : ℝ) : Prop where
  k : leafSup b g f 2 (tensorLength g k ∘ Φ f) +
      leafSup b g f 4 (tensorLength g k ∘ Φ f) +
      bulk b g f 4 (tensorLength g k ∘ Φ f) ≤ ENNReal.ofReal (A * ε)
  theta : leafSup b g f 2 (thetaSize c g f dt) + leafSup b g f 4 (thetaSize c g f dt) +
      bulk b g f 2 (thetaSize c g f dt) + bulk b g f 4 (thetaSize c g f dt) +
      bulk b g f 6 (thetaSize c g f dt) ≤ ENNReal.ofReal (A * (d^2 * ε))
  lapse : leafSup b g f 4 (vLength c g f dt) + bulk b g f 2 (DvLength c g f dt) +
      bulk b g f 2 (gradLength c g f dt) + bulk b g f 4 (gradLength c g f dt) +
      bulk b g f 2 (DqLength c g f dt) + bulk b g f 2 (D2aLength c g f dt) ≤
        ENNReal.ofReal (A * (d * ε))
  theta_half : ∀ s ∈ times b, ∀ i j : Fin 3,
    size (1/2) (fun y => (Continuity.thetaExt c g f dt (s,y) (axis i) (axis j) : ℂ)) ≤
      ENNReal.ofReal (A * (d^2 * ε))
  v_half : ∀ s ∈ times b, ∀ i : Fin 3,
    size (1/2) (fun y => (v c g f dt (s,y) (axis i) : ℂ)) ≤ ENNReal.ofReal (A * (d * ε))
  metric_half : ∀ s ∈ times b, ∀ i j k : Fin 3,
    size (1/2) (fun y => (grad g (Φ f (s,y)) i j k : ℂ)) ≤ ENNReal.ofReal (A * ε)

namespace Result
variable {b c d ε A : ℝ} {g k : Field} {f dt : Label → ℝ}
    (h : Result b c d ε g k f dt A)

private theorem pair {x y z : ℝ≥0∞} (h : x+y ≤ z) : x ≤ z ∧ y ≤ z :=
  ⟨le_self_add.trans h,le_add_self.trans h⟩

include h

theorem kM2 : leafSup b g f 2 (tensorLength g k ∘ Φ f) ≤ ENNReal.ofReal (A * ε) :=
  (pair (pair h.k).1).1

theorem kM4 : leafSup b g f 4 (tensorLength g k ∘ Φ f) ≤ ENNReal.ofReal (A * ε) :=
  (pair (pair h.k).1).2

theorem k4 : bulk b g f 4 (tensorLength g k ∘ Φ f) ≤ ENNReal.ofReal (A * ε) := (pair h.k).2

theorem thetaM2 : leafSup b g f 2 (thetaSize c g f dt) ≤ ENNReal.ofReal (A * (d^2 * ε)) :=
  (pair (pair (pair (pair h.theta).1).1).1).1

theorem thetaM4 : leafSup b g f 4 (thetaSize c g f dt) ≤ ENNReal.ofReal (A * (d^2 * ε)) :=
  (pair (pair (pair (pair h.theta).1).1).1).2

theorem theta2 : bulk b g f 2 (thetaSize c g f dt) ≤ ENNReal.ofReal (A * (d^2 * ε)) :=
  (pair (pair (pair h.theta).1).1).2

theorem theta4 : bulk b g f 4 (thetaSize c g f dt) ≤ ENNReal.ofReal (A * (d^2 * ε)) :=
  (pair (pair h.theta).1).2

theorem theta6 : bulk b g f 6 (thetaSize c g f dt) ≤ ENNReal.ofReal (A * (d^2 * ε)) :=
  (pair h.theta).2

theorem M4v : leafSup b g f 4 (vLength c g f dt) ≤ ENNReal.ofReal (A * (d * ε)) :=
  (pair (pair (pair (pair (pair h.lapse).1).1).1).1).1

theorem Dv2 : bulk b g f 2 (DvLength c g f dt) ≤ ENNReal.ofReal (A * (d * ε)) :=
  (pair (pair (pair (pair (pair h.lapse).1).1).1).1).2

theorem da2 : bulk b g f 2 (gradLength c g f dt) ≤ ENNReal.ofReal (A * (d * ε)) :=
  (pair (pair (pair (pair h.lapse).1).1).1).2

theorem da4 : bulk b g f 4 (gradLength c g f dt) ≤ ENNReal.ofReal (A * (d * ε)) :=
  (pair (pair (pair h.lapse).1).1).2

theorem Dq2 : bulk b g f 2 (DqLength c g f dt) ≤ ENNReal.ofReal (A * (d * ε)) :=
  (pair (pair h.lapse).1).2

theorem D2a2 : bulk b g f 2 (D2aLength c g f dt) ≤ ENNReal.ofReal (A * (d * ε)) :=
  (pair h.lapse).2

end Result
end Curvature.Initial.Incoming
