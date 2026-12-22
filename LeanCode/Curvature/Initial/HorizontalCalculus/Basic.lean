import Curvature.Initial.ForcedStrip
import Curvature.Initial.IncomingMultipliers.Basic

/-!
# Single-leaf input for horizontal calculus

For `st:fd062-2:products`, the geometry and all coefficient
estimates concern only the specified direction. The phase at any
other direction is immaterial. The same constant controls all the
horizontal coefficient orders.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


abbrev Coeff (m : Plane → ℝ) (C : ℝ) :=
  ContDiff ℝ ∞ m ∧ ∀ ρ : ℝ, |ρ| ≤ 3/2 →
    Nonempty (Action (IncomingMultipliers.embed m) ρ C)

def symbols (g : Field) (F : Phase) (w : Sphere) (s : ℝ) (y : Plane) :=
  ForcedStrip.Low.symbolLength g (F.X w (s,y))

structure LeafData (C ε d : ℝ) (g : Field) (F : Phase) (w : Sphere) (s : ℝ) : Prop where
  time : s ∈ times 2
  one : 1 ≤ C
  small : ε ∈ Ioc (0:ℝ) 1
  metric : ∀ x, (g x).PosDef
  smooth : ContDiff ℝ ∞ g
  elliptic : ∀ x v, 1/2 * ‖v‖^2 ≤ form (g x) v v ∧ form (g x) v v ≤ 2*‖v‖^2
  slope : ∀ y, ‖Parabolic.Graph.slope (F.f w) (s,y)‖ ≤ 1
  density : ∀ y, 1/2 ≤ F.rho g w s y ∧ F.rho g w s y ≤ 4
  smooth_u : ContDiffOn ℝ ∞ (fun x => F.u (x,w)) (F.S w)
  regular : ∀ x ∈ F.S w, F.du w x ≠ 0
  lower : ∀ i j : Fin 3, Coeff (fun y => g (F.X w (s,y)) i j) C
  upper : ∀ i j : Fin 3, Coeff (fun y => (g (F.X w (s,y)))⁻¹ i j) C
  inverse : ∀ i j : Fin 2, Coeff (fun y => (F.gamma g w s y)⁻¹ i j) C
  column : ∀ i : Fin 2, ∀ j : Fin 3, Coeff (fun y => F.push w s y (axis i) j) C
  weight : Coeff (F.rho g w s) C
  reciprocal : Coeff (fun y => (F.rho g w s y)⁻¹) C
  lapse : Coeff (fun y => F.a g w (F.X w (s,y))) C
  drift : ∀ i : Fin 2, Coeff (fun y => F.foot w (F.drift g w (F.X w (s,y))) i) (C * (d^2 * ε))
  connection₂ : eLpNorm (symbols g F w s) 2 volume ≤ ENNReal.ofReal (C * ε)
  connection₄ : eLpNorm (symbols g F w s) 4 volume ≤ ENNReal.ofReal (C * ε)
  connection : MemLp (symbols g F w s) ⊤ volume

end Curvature.Initial.HorizontalCalculus
