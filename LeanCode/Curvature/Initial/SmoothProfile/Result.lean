import Curvature.Initial.PacketInput.Profile

/-!
# Norms of the actual profile and the normalized symbol

For `st:scalar-assembly:selected-packet:words`, keep the Cartesian
angular-frequency H¹ norm of the entire array, the square sum of
the Cartesian gradient and the metric mixed Hessian seminorm.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open scoped ENNReal
open Sobolev (classicalGradient)
open StructuredSymbol (Symbol S1 S3)
open DiagonalCaps (H1real)
open AngularChain (d)

local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

variable {P : Parameters} {ε : ℝ} (D : Input P ε) (W : Word)

def remainder (x : Space) (w : Sphere) := W.amplitude D plus (x,w) - W.background w

def dr (w : Sphere) (x : Space) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => d (remainder D W x) w (frame w i)

def backgroundSize (w : Sphere) : ℝ :=
  √(∑ i, d W.background w (frame w i)^2)

def spatial (w : Sphere) (x : Space) := W.amplitude D plus (x,w)

structure BoundsBeforeNormalization (C : ℝ) : Prop where
  one : 1 ≤ C
  domain : ∀ x w, D.prepared.state plus (x,w) ∈ State.B
  smooth : ContMDiff A 𝓘(ℝ,ℝ) ∞ (W.amplitude D plus)
  off : ∀ x w, 3/2 ≤ ‖x‖ → remainder D W x w = 0
  background : ∀ w, ‖W.background w‖ + backgroundSize W w ≤ C * W.V ε
  value : ∀ x w, ‖W.amplitude D plus (x,w)‖ ≤ C * W.V ε
  low : ∀ x w, ‖remainder D W x w‖ ≤ C * ε
  angular : ∀ x w, ‖dr D W w x‖ ≤ C * ε
  mixed : ∀ w, H1real (dr D W w) ≤ ENNReal.ofReal (C * ε)
  two : ∀ w, eLpNorm (classicalGradient (spatial D W w)) 2 volume ≤ ENNReal.ofReal (C * ε)
  four : ∀ w, eLpNorm (classicalGradient (spatial D W w)) 4 D.geometry.volumeG ≤ ENNReal.ofReal (C * ε)
  leaf : ∀ w, D.geometry.traceSup w (classicalGradient (spatial D W w)) ≤ ENNReal.ofReal (C * ε)
  hessian : ∀ w, eLpNorm ((D.geometry.phase w).realSize (spatial D W w)) 2 D.geometry.volumeG ≤
    ENNReal.ofReal (C * ε)

structure Sizes (C : ℝ) : Prop extends BoundsBeforeNormalization D W C where
  normalized : ∃ b : Symbol D.geometry.R₀, ContMDiff A 𝓘(ℝ,ℂ) ∞ b.value ∧
    (∀ x w, b.value (x,w) = ((W.amplitude D plus (x,w) / W.V ε : ℝ) : ℂ)) ∧
    (∀ w, b.background w = ((W.background w / W.V ε : ℝ) : ℂ)) ∧
    (∀ x w, b.remainder (x,w) = ((remainder D W x w / W.V ε : ℝ) : ℂ)) ∧
    S1 D.geometry b C ∧ S3 D.geometry b (C * ε / W.V ε)

end Curvature.Initial.SmoothProfile
