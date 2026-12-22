import Curvature.Initial.LapseRecovery
import Curvature.Initial.IncomingCoefficients.Basic
import Curvature.Initial.PrefixTilt.Frame

/-!
# Quantities for the trial curvature estimate

Lemma `st:fd067-2:curvature`. The two plane quantities keep all
ordered derivatives, with the differentiating direction first.
The lower order terms are measured in the rotated graph chart.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

def third (f : Label → ℝ) (w : Label) (i j k : Fin 2) :=
  spatial i (fun z => hessian f z j k) w

def thirdSize (f : Label → ℝ) (w : Label) :=
  √(∑ i, ∑ j, ∑ k, third f w i j k ^ 2)

def laplace (f : Label → ℝ) (w : Label) := ∑ j, hessian f w j j

def laplaceSize (f : Label → ℝ) (w : Label) := √(∑ i, (∑ j, third f w i j j)^2)

def lowerOrder (c : ℝ) (g k : Field) (f dt : Label → ℝ) (w : Label) :=
  thetaSize c g f dt w + partialLength g (Φ f w) + tensorLength g k (Φ f w) +
    gradLength c g f dt w + IncomingCoefficients.change g f w

def forcing (c : ℝ) (g k : Field) (f dt : Label → ℝ) (w : Label) :=
  ricciLength g (Φ f w) + derivativeLength g k (Φ f w) + secondPartialLength g (Φ f w) +
    gradLength c g f dt w + D2aLength c g f dt w + lowerOrder c g k f dt w ^ 2

def gaussSource (c : ℝ) (g : Field) (f dt : Label → ℝ) (w : Label) :=
  ricciLength g (Φ f w) + thetaSize c g f dt w ^ 2

def correction (g : Field) (f : Label → ℝ) (w : Label) :=
  Parabolic.Graph.C (g (Φ f w)) (RicciCoordinates.grad g (Φ f w)) (slope f w)

def graphVector (f : Label → ℝ) (w : Label) (i : Fin 2) := X (slope f w) i

theorem third_bound (f : Label → ℝ) (w : Label) (i j k : Fin 2) :
    |third f w i j k| ≤ thirdSize f w := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun a => third f w i j a ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
      ((Finset.single_le_sum (f := fun a => ∑ l, third f w i a l ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ _)).trans
          (Finset.single_le_sum (f := fun a => ∑ l, ∑ m, third f w a l m ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ _)))

theorem lower_nonneg (c : ℝ) (g k : Field) (f dt : Label → ℝ) (w : Label) :
    0 ≤ lowerOrder c g k f dt w := by
  unfold lowerOrder thetaSize partialLength tensorLength gradLength
    IncomingCoefficients.change Continuity.norm₂ Continuity.length
  positivity

theorem forcing_nonneg (c : ℝ) (g k : Field) (f dt : Label → ℝ) (w : Label) :
    0 ≤ forcing c g k f dt w := by
  unfold forcing ricciLength derivativeLength gradLength secondPartialLength
    D2aLength Continuity.norm₂ Continuity.norm₃ Continuity.length
  positivity

end Curvature.Initial.TrialCurvature
