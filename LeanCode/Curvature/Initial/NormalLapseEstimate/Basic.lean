import Curvature.Initial.TrialPrefix
import Curvature.Initial.BranchEnergy
import Curvature.Initial.Annulus.Auxiliary.Basic

/-!
# Quantities for the differentiated normal lapse equation

Lemma 55.3 (`st:fd069-2:differentiated`). The small defect
assumption uses just the three indicated pointwise lengths.
The estimates retain the upper time and both caps, and use the
same lapse and phase jets as the trial hypothesis.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.NormalLapseEstimate
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength ricciLength Na)
open SpatialBounds (vLength DqLength D2aLength thetaSize partialLength)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


def L (d ε : ℝ) := (1 + d^4 * ε) * ε

def Defect (b ε : ℝ) (g k : Field) (f : Label → ℝ) (CD : ℝ) : Prop :=
  ∀ w ∈ box b, Annulus.jLength g k (Φ f w) + Annulus.covJLength g k (Φ f w) +
    Annulus.dELength g k (Φ f w) ≤ CD * ε

def defectSize (g k : Field) (f : Label → ℝ) (w : Label) :=
  Annulus.covJLength g k (Φ f w) + Annulus.dELength g k (Φ f w)

def R₀ (g k : Field) (f : Label → ℝ) (w : Label) :=
  derivativeLength g k (Φ f w) + ricciLength g (Φ f w)

def W (c : ℝ) (g : Field) (f dt : Label → ℝ) (w : Label) :=
  partialLength g (Φ f w) + thetaSize c g f dt w + vLength c g f dt w

def Nq (c : ℝ) (g : Field) (f dt : Label → ℝ) (w : Label) :=
  Continuity.cartesian c f dt (Na c g f dt) (Parabolic.Graph.normal g f w) w

def total (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  BranchEnergy.top b (1/2) (Function.curry (Na c g f dt)) +
  BranchEnergy.mixed b 1 (Function.curry (Na c g f dt)) +
  BranchEnergy.mixed b (-1/2) (Function.curry (Nq c g f dt)) +
  leafSup b g f 2 (Na c g f dt) + leafSup b g f 4 (Na c g f dt) +
  bulk b g f 2 (DqLength c g f dt)

structure Result (b c d ε : ℝ) (g : Field) (f dt : Label → ℝ) (K : ℝ) : Prop where
  bound : total b c g f dt ≤ ENNReal.ofReal (K * L d ε)
  mem : ∀ s ∈ times b,
    MemLp (fun y => Na c g f dt (s,y)) 2 (Continuity.area g f s) ∧
    MemLp (fun y => Nq c g f dt (s,y)) 2 (Continuity.area g f s)

namespace Result
variable {b c d ε K : ℝ} {g : Field} {f dt : Label → ℝ} (h : Result b c d ε g f dt K)
include h

theorem qM2 : leafSup b g f 2 (Na c g f dt) ≤ ENNReal.ofReal (K * L d ε) :=
  le_add_self.trans (le_self_add.trans (le_self_add.trans h.bound))

theorem qM4 : leafSup b g f 4 (Na c g f dt) ≤ ENNReal.ofReal (K * L d ε) :=
  le_add_self.trans (le_self_add.trans h.bound)

theorem Dq2 : bulk b g f 2 (DqLength c g f dt) ≤ ENNReal.ofReal (K * L d ε) :=
  le_add_self.trans h.bound

end Result
end Curvature.Initial.NormalLapseEstimate
