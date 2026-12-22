import Curvature.Initial.StripParabolic.Angular
import Curvature.Initial.IncomingAll

/-!
# Parabolic estimate with ordinary level supremum

Lemma 49.34, `st:fd062-2:parabolic`. A single threshold and
constant apply to every trial prefix and all three forcing orders.
The graph-pullback result is stated for any scalar with the
required decay. In the angular specialization both differential
operators are the given within-strip operators.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open Parabolic.Graph (Field metric slope normal horizontal Φ)
open IncomingCoefficients (B)
open Continuity (rho a)
open MeasurableScale (Data jet)

open Local (rotate)
open ForcedStrip (Phase S2)
open Angular (Sphere)
open RicciCoordinates (form Mat)
open Parabolic.Graph (Ambient)

open Continuity (Incoming)

def constant (C : ℝ) := cost (coefficientCost (IncomingAll.constant C))
def smallness (C : ℝ) := min 1 (threshold (coefficientCost (IncomingAll.constant C)))

theorem constant_one (C : ℝ) : 1 ≤ constant C :=
  cost_one (coefficientCost_one (IncomingAll.constant_one C))

theorem smallness_mem (C : ℝ) : smallness C ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_min zero_lt_one (threshold_pos (coefficientCost_one (IncomingAll.constant_one C))),
    min_le_left ..⟩

variable {C ε r d b : ℝ} {g k : Field} {T : WithTop ℝ}

theorem parabolic {Q : Mat 3} {u : Incoming (rotate Q g) (rotate Q k) T}
    (H : TrialPrefix C ε g k Q u r d) (hs : d^2 * ε ≤ smallness C)
    {p : Label → ℝ} (hp : Data r p) (hz : ∀ y, p (-2,y) = 0) (o : Order b) :
    mixed r (b+2) (cast p) + top r (b+1) (cast p) +
      mixed r b (cast (N r (rotate Q g) u.solution.f u.solution.dt p)) ≤
      ENNReal.ofReal (constant C) *
        mixed r b (cast (L r (rotate Q g) u.solution.f u.solution.dt p)) :=
  graph H (IncomingAll.estimates H (le_min_iff.mp hs).1).multipliers
    (IncomingAll.constant_one C) (le_min_iff.mp hs).2 hp hz o

theorem strip {F : Phase} {w : Sphere}
    {u : Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) T}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (hs : d^2 * ε ≤ smallness C)
    (he : EqOn (F.f w) u.solution.f (box 2)) (hf : S2 F)
    {φ : Ambient → ℝ} (hd : DifferentiableOn ℝ φ (F.S w))
    (hp : Data 2 (φ ∘ F.X w)) (o : Order b) :
    F.ParabolicBound w g (constant C) b φ :=
  angular H (IncomingAll.estimates H (le_min_iff.mp hs).1).multipliers
    (IncomingAll.constant_one C) (le_min_iff.mp hs).2 he hf hd hp o

theorem uniform (C₀ : ℝ) (_h : 1 ≤ C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ τ ∈ Ioc (0:ℝ) 1,
      ∀ {ε r d : ℝ} {g k : Field} {Q : Mat 3} {T : WithTop ℝ}
        {u : Incoming (rotate Q g) (rotate Q k) T},
      TrialPrefix C₀ ε g k Q u r d → d^2 * ε ≤ τ →
      ∀ {p : Label → ℝ}, Data r p → (∀ y, p (-2,y) = 0) →
      ∀ b ∈ ({0,-3/2,-1/2} : Set ℝ),
        mixed r (b+2) (cast p) + top r (b+1) (cast p) +
          mixed r b (cast (N r (rotate Q g) u.solution.f u.solution.dt p)) ≤
          ENNReal.ofReal K * mixed r b (cast (L r (rotate Q g) u.solution.f u.solution.dt p)) :=
  ⟨constant C₀,constant_one _,smallness C₀,smallness_mem _,
    by
      intro ε r d g k Q T u H hs p hp hz b hb
      exact parabolic H hs hp hz (order_of_mem hb)⟩

end Curvature.Initial.StripParabolic
