import Curvature.Initial.ForcedStrip.Variation

/-!
# Finiteness of the angular fields

Item (Q) of Definition 49.5. The three vector remainders only
occur in the indicated horizontal component norms. Covariant
derivatives always act on the original fields.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (stripLp stripSup timeSup leafH mixedH horizontal mixedComponents)

namespace Phase

variable (F : Phase) (w : Sphere) (g : Field) (d : Direction w)

def coordinate (V : Ambient → Ambient) (i : Fin 3) (x : Ambient) := V x i

def firstRemainder (x : Ambient) := F.W w g d x - d.e

def secondRemainder (x : Ambient) := F.Z w g d x + w.val

def firstLapseSize :=
  timeSup (fun s => leafH F w s 1 (F.v w g d)) + mixedH F w 2 2 (F.v w g d) +
  stripSup F w (F.v w g d) + mixedH F w 2 (1/2) (F.r w g d) +
  timeSup (fun s => leafH F w s (-1/2) (F.r w g d)) +
  mixedH F w 2 (-3/2) (F.nScalar g w (F.r w g d))

def firstNormalSize :=
  F.tensorNorm g w 2 (F.T₁ w g d) + F.derivativeNorm g w (F.T₁ w g d) +
  stripSup F w (fun x => Continuity.length (g x) (F.W w g d x)) +
  stripLp F g w 2 (F.vectorPPLength g w (F.W w g d)) +
  mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w (F.W w g d))) +
  horizontal F w 2 2 (coordinate (F.firstRemainder w g d)) +
  horizontal F w ⊤ (5/4) (coordinate (F.firstRemainder w g d))

def secondLapseSize :=
  mixedH F w 2 (3/2) (F.secondLapse w g d) +
  timeSup (fun s => leafH F w s (1/2) (F.secondLapse w g d)) +
  mixedH F w 2 (-1/2) (F.nScalar g w (F.secondLapse w g d)) +
  stripLp F g w 2 (F.tensorPLength g w (F.T₂ w g d))

def secondNormalSize :=
  stripLp F g w 2 (F.vectorPPLength g w (F.Z w g d)) +
  mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w (F.Z w g d))) +
  horizontal F w 2 2 (coordinate (F.secondRemainder w g d)) +
  horizontal F w ⊤ (5/4) (coordinate (F.secondRemainder w g d))

def C1Path (φ : Ambient → ℝ) : Prop :=
  ∃ V : ℝ → Norms.Horizontal 3, ContDiffOn ℝ 1 V (times 2) ∧
    ∀ s ∈ times 2, Norms.Represents (fun y => (F.pullScalar w φ s y : ℂ)) (V s)

end Phase

structure Finiteness (g : Field) (F : Phase) : Prop where
  lapse : ∀ w d, F.firstLapseSize w g d < ⊤
  normal : ∀ w d, F.firstNormalSize w g d < ⊤
  secondLapse : ∀ w d, F.secondLapseSize w g d < ⊤
  secondNormal : ∀ w d, F.secondNormalSize w g d < ⊤
  time : ∀ w d, F.C1Path w (F.v w g d)
  timeW : ∀ w d i, F.C1Path w (Phase.coordinate (F.firstRemainder w g d) i)
  timeZ : ∀ w d i, F.C1Path w (Phase.coordinate (F.secondRemainder w g d) i)

end Curvature.Initial.ForcedStrip
