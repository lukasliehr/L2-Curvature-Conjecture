import Curvature.Initial.ForcedStrip.Norms.Basic
import Curvature.Initial.ForcedStrip.Geometry.Tensor

/-!
# Calculus inputs on a closed graph strip

Definition 49.5 (`st:initial-angular:setting`). The finite list of
types is fixed before the uniform constant is chosen. Trace and
incoming-value comparisons use the same fields, with the original
component sums in horizontal Sobolev norms. The temporal derivative
of the pullback is relative to the closed interval.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Continuity (times)
open Norms (stripLp timeSup timeLp leafH mixedH components componentsH size)

structure Types where
  members : Finset (ℕ × ℕ)
  scalar : (0,0) ∈ members
  vector : (1,0) ∈ members
  covector : (0,1) ∈ members
  operator : (1,1) ∈ members
  covariant : (0,2) ∈ members

def Regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set Ambient) (u : Ambient → E) : Prop :=
  ∀ x ∈ S, ∃ (V : Set Ambient) (f : Ambient → E), IsOpen V ∧ x ∈ V ∧
    ContDiffOn ℝ ∞ f V ∧ EqOn f u (V ∩ S)

namespace Phase
variable (F : Phase) (g : Field) (w : Sphere) {r t : ℕ}

def timePartial (φ : Ambient → ℝ) (s : ℝ) (y : Plane) :=
  derivWithin (fun v => F.pullScalar w φ v y) (times 2) s

def timeHalf (φ : Ambient → ℝ) :=
  timeLp 2 fun s => size (1/2) fun y => (F.timePartial w φ s y : ℂ)

def tensorNorm (p : ℝ≥0∞) (u : Ambient → AmbientTensor r t) :=
  stripLp F g w p (tensorLength g u)

def derivativeNorm (u : Ambient → AmbientTensor r t) :=
  stripLp F g w 2 (F.tensorDLength g w u)

def energy (u : Ambient → AmbientTensor r t) :=
  F.tensorNorm g w 2 u + F.derivativeNorm g w u

def traceNorm (u : Ambient → AmbientTensor r t) :=
  timeSup fun s => componentsH F w s (1/2) (components u)

end Phase

/-- Item (P2). The area measure does not enter the planar Sobolev norm. -/
structure Pullback (CL ε : ℝ) (g : Field) (F : Phase) : Prop where
  isometric : ∀ w s ρ φ, leafH F w s ρ φ =
    size ρ (fun y => (F.pullScalar w φ s y : ℂ))
  estimate : ∀ (w : Sphere) (φ : Ambient → ℝ), Regular (F.S w) φ →
    mixedH F w 2 (1/2) (F.nScalar g w φ) < ⊤ → mixedH F w 2 2 φ < ⊤ →
    F.timeHalf w φ ≤ ENNReal.ofReal CL *
      (mixedH F w 2 (1/2) (F.nScalar g w φ) + ENNReal.ofReal ε * mixedH F w 2 2 φ)

/-- Items (P4) and (P5), uniformly over the prescribed tensor types. -/
structure Traces (T : Types) (CL : ℝ) (g : Field) (F : Phase) : Prop where
  trace : ∀ w {r t : ℕ}, (r,t) ∈ T.members →
    ∀ u : Ambient → AmbientTensor r t, Regular (F.S w) u →
      F.energy g w u < ⊤ → F.traceNorm w u ≤ ENNReal.ofReal CL * F.energy g w u
  incoming : ∀ w {r t : ℕ}, (r,t) ∈ T.members →
    ∀ u : Ambient → AmbientTensor r t, Regular (F.S w) u → F.energy g w u < ⊤ →
      (∀ x ∈ F.P w (-2), u x = 0) →
      F.tensorNorm g w 2 u ≤ ENNReal.ofReal CL * F.derivativeNorm g w u

end Curvature.Initial.ForcedStrip
