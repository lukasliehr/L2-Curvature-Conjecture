import Curvature.Initial.ForcedStrip.Cap
import Curvature.Initial.ForcedStrip.Leaf.Derivative
import Curvature.Initial.ForcedStrip.Leaf.Estimates
import Curvature.Initial.ForcedStrip.Leaf.Multiplier
import Curvature.Initial.ForcedStrip.Leaf.Contraction
import Curvature.Initial.ForcedStrip.Norms
import Curvature.Initial.ForcedStrip.Low

/-!
# Standing assumptions on the incoming angular strip

Definition 49.5 (`st:initial-angular:setting`). Fix the tensor types
before the constant, with the same constant in all directions.
The assumptions concern one family of graphs with one ambient
metric and second form. The consequences about extensions through
both caps and metric comparison require no extra input.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Label Ambient Plane slope)
open Continuity (times box)
open Norms (leafH leafLp c)

/-- The five assertions in (P3), including their restrictions to
the finite collection and the specified Sobolev extensions. -/
structure LeafCalculus (T : Types) (CL : ℝ) (g : Field) (F : Phase) : Prop where
  norms : Leaf.Estimates T CL g F
  paired : Leaf.Contraction T CL g F
  coefficient : Leaf.Multiplier T CL g F
  derivative : Leaf.Derivative CL g F

/-- All the (P) assumptions for a single family. -/
structure Inputs (T : Types) (CL ε : ℝ) (g : Field) (F : Phase) : Prop where
  angular : AngularEstimates CL g F
  chart : Pullback CL ε g F
  leaf : LeafCalculus T CL g F
  traces : Traces T CL g F

/-- A strip datum. The equation uses the geometric definitions of
(S3). The norms in the hypotheses use the conventions of (S4). -/
structure Datum (T : Types) (CL ε : ℝ) (g k : Field) (F : Phase) : Prop where
  ambient : S1 CL ε g k
  inverse : S2 F
  equation : S3 g k F
  low : Low CL ε g k F
  calculus : Inputs T CL ε g F
  finite : Finiteness g F

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere} {s : ℝ}

/-- The size in the chart is definitionally the size in planar
coordinates, even at an order with no function representative. -/
theorem pullback_isometry (F : Phase) (w : Sphere) (s ρ : ℝ) (φ : Ambient → ℝ) :
    leafH F w s ρ φ = Norms.size ρ (fun y => (F.pullScalar w φ s y : ℂ)) :=
  rfl

theorem Low.slope_bound (h : Low CL ε g k F) (w : Sphere) (s : ℝ)
    (hs : s ∈ times 2) (y : Plane) : ‖slope (F.f w) (s,y)‖ ≤ CL*ε :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (h.height w (s,y) ⟨hs,trivial⟩)

namespace Datum

variable (h : Datum T CL ε g k F)
include h

theorem drift (w : Sphere) {z : Label} (hz : z ∈ box 2) :
    HasDerivWithinAt (fun t => F.X w (t,z.2))
      (F.a g w (F.X w z) • F.N g w (F.X w z) + F.drift g w (F.X w z)) (times 2) z.1 ∧
    F.du w (F.X w z) (F.drift g w (F.X w z)) = 0 :=
  h.inverse.drift h.ambient.data.positive w hz

theorem density (w : Sphere) (hs : s ∈ times 2) (y : Plane) :
    (c CL ε)⁻¹ ≤ F.rho g w s y ∧ F.rho g w s y ≤ c CL ε :=
  (Norms.spectral h.ambient hs (h.low.slope_bound w s hs) y).2

theorem comparison (hs : s ∈ times 2) {φ : Ambient → ℝ}
    (hφ : Regular (F.S w) φ) :
    ENNReal.ofReal ((c CL ε)⁻¹) * leafH F w s 0 φ ^ 2 ≤ leafLp F g w s 2 φ ^ 2 ∧
    leafLp F g w s 2 φ ^ 2 ≤ ENNReal.ofReal (c CL ε) * leafH F w s 0 φ ^ 2 :=
  Norms.scalar_comparison h.ambient hs (h.low.slope_bound w s hs)
    ((Leaf.smooth_of_regular hφ s).pull_continuous hs)

/-- All seven quantities in (Q) have smooth closed-strip restrictions.
Their finiteness is the separate hypothesis `Datum.finite`. -/
theorem variations (d : Direction w) :
    Regular (F.S w) (F.v w g d) ∧ Regular (F.S w) (F.r w g d) ∧
    Regular (F.S w) (F.secondLapse w g d) ∧ Regular (F.S w) (F.W w g d) ∧
    Regular (F.S w) (F.Z w g d) ∧ Regular (F.S w) (F.T₁ w g d) ∧
    Regular (F.S w) (F.T₂ w g d) :=
  ⟨h.inverse.regular_v h.ambient d,h.inverse.regular_r h.ambient d,
    h.inverse.regular_secondLapse h.ambient d,h.inverse.regular_W h.ambient d,
    h.inverse.regular_Z h.ambient d,h.inverse.regular_T₁ h.ambient d,
    h.inverse.regular_T₂ h.ambient d⟩

end Datum
end Curvature.Initial.ForcedStrip
