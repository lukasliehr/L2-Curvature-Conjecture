import Curvature.Initial.IncomingAll.Basic
import Curvature.Initial.IncomingCoefficients

/-!
# Incoming estimates and all graph coefficients

Lemma `st:fd067-2:incoming`. The threshold one and the same
constant apply to the three spatial sums, the coefficient norms
and every horizontal multiplier over the full range of orders.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingAll
open Parabolic.Graph (Field Ambient Plane Label Φ metric normal horizontal)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

def constant (C : ℝ) := common (Incoming.constant C) (IncomingCoefficients.constant C)

theorem constant_one (C : ℝ) : 1 ≤ constant C := common_one _ _

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

theorem estimates (h : TrialPrefix C ε g k Q u b d) (hs : d^2 * ε ≤ 1) :
    Result b h.prefix.cap d ε (rotate Q g) (rotate Q k) u.solution.f u.solution.dt (constant C) :=
  from_inputs h hs (Incoming.estimates h hs) (IncomingCoefficients.estimates h hs)

theorem incoming (C₀ : ℝ) (_h : 1 ≤ C₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ τ ∈ Ioc (0:ℝ) 1, ∀ {ε b d : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
      {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
      (h : TrialPrefix C₀ ε g k Q u b d), d^2 * ε ≤ τ →
        Result b h.prefix.cap d ε (rotate Q g) (rotate Q k) u.solution.f u.solution.dt K :=
  ⟨constant C₀,constant_one _,1,⟨one_pos,le_rfl⟩,fun h => estimates h⟩

end Curvature.Initial.IncomingAll
