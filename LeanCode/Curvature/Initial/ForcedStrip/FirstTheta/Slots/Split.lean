import Curvature.Initial.ForcedStrip.VectorTrace.Elliptic.Recovery

/-!
# Splitting tensor square sums at a graph point

Lemma 49.23 (`st:initial-angular:first-T`). Split first in the
derivative direction and then in both value slots. The normal row
is a full ambient vector, while every tangent row has one further
normal component.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstTheta

open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field Mat form_symm)
open Continuity (length frame)
open VectorTrace VectorTrace.Elliptic
open Norms (magnitude)
open Low (vectorSize)
open LapseMultipliers (length_sq)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (d : Direction w) {x : Ambient}

local notation "N" => F.N g w
local notation "a" => F.a g w
local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "θ" => F.thetaArray g w
local notation "L" => F.leafFrame g w
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


include H

theorem derivative_sq {r t : ℕ} (hx : x ∈ F.S w) (A : Ambient → AmbientTensor r t) :
    F.tensorDLength g w A x ^ 2 = F.tensorPLength g w A x ^ 2 +
      Norms.length (g x) (F.tensorN g w A x) ^ 2 := by
  let D := ((toFrame (g x)).comp (tensorLinear F g w A x)).toContinuousLinearMap
  let P : Chart.Form Ambient :=
    (innerSL ℝ (E := AmbientTensor r t)).bilinearComp D D
  have he (Y : Ambient) : P Y Y = Norms.length (g x) (F.tensorD g w A x Y) ^ 2 :=
    real_inner_self_eq_norm_sq (D Y)
  rw [Phase.tensorDLength,Phase.tensorPLength,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have hh := LapseMultipliers.split H hx P
  simp only [he] at hh
  exact hh

theorem row_sq (hx : x ∈ F.S w) (A : AmbientTensor 0 2) (Y : Ambient) :
    length (g x) (sharp (g x) A Y) ^ 2 =
      (∑ j, covTwo A Y (L x j) ^ 2) + covTwo A Y (N x) ^ 2 := by
  have hp := H.ambient.data.positive x
  let Z := sharp (g x) A Y
  have he := congrArg (form (g x) Z) (LapseMultipliers.resolve H hx Z)
  rw [length_sq hp]
  simp only [map_add,map_sum,map_smul,smul_eq_mul,← sq] at he
  unfold Z at he
  rw [← he]
  simp only [sharp_pair hp]

theorem tensor_sq (hx : x ∈ F.S w) (A : AmbientTensor 0 2) :
    Norms.length (g x) A ^ 2 =
      (∑ i, ((∑ j, covTwo A (L x i) (L x j) ^ 2) + covTwo A (L x i) (N x) ^ 2)) +
        length (g x) (sharp (g x) A (N x)) ^ 2 := by
  rw [covTwo_split H hx]
  exact congrArg (· + length (g x) (sharp (g x) A (N x)) ^ 2)
    (Finset.sum_congr rfl fun _ _ => row_sq H hx A _)

end Curvature.Initial.ForcedStrip.FirstTheta
