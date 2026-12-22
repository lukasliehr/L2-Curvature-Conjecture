import Curvature.Initial.LapseRecovery.Trace

/-!
# Lapse bounds from the four tangential norms

Lemma `st:fd067-2:lapse-recovery`. This estimate applies to every
normalized prefix and uses no trial bound or smallness assumption.
The constant is fixed by the preparation constant before the choice
of a metric, direction, graph, terminal time or input size.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LapseRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix frame length a Na gradA covVector projection
  gradLength tangentLength bulk leafSup)
open SpatialBounds (thetaSize vSharp vLength DqLength DvLength D2aLength)
open GraphExtension (plus U time)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {b c ε C : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {x : Ambient}

def cost (C : ℝ) : ℝ≥0∞ := 1 + 54 + 2292 + vectorCost C + lapseCost C

theorem cost_finite (C : ℝ) : cost C < ⊤ := by
  have hv := vectorCost_finite C
  have hl := lapseCost_finite C
  unfold cost
  finiteness

def constant (C : ℝ) : ℝ := (cost C).toReal

theorem ofReal_constant (C : ℝ) : ENNReal.ofReal (constant C) = cost C :=
  ENNReal.ofReal_toReal (cost_finite C).ne

theorem constant_one (C : ℝ) : 1 ≤ constant C := by
  rw [← ENNReal.one_le_ofReal,ofReal_constant,cost]
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))

variable {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
    (H : NormalizedPrefix C ε g k Q u b)
local notation "g'" => rotate Q g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

local notation "α" => a g' f' dt'
local notation "δ" => gradLength c' g' f' dt'
local notation "θ" => thetaSize c' g' f' dt'
local notation "T" => tangentLength c' g' f' dt'
local notation "V" => vLength c' g' f' dt'
local notation "q" => Na c' g' f' dt'
local notation "∂q" => DqLength c' g' f' dt'
local notation "∂v" => DvLength c' g' f' dt'
local notation "∂²a" => D2aLength c' g' f' dt'

local notation "R₀" => R b c' g' f' dt'
include H

theorem recovery (hf : R₀ < ⊤) :
    result b c' g' f' dt' ≤ ENNReal.ofReal (constant C) * R₀ := by
  rw [result,ofReal_constant,cost,add_mul,add_mul,add_mul,add_mul,one_mul,
    add_assoc (_ + _ + bulk b g' f' 2 ∂v)]
  exact add_le_add (add_le_add (add_le_add (add_le_add (leaf_grad_R H)
    (tangent_R H)) (Dv_R H)) (M4_v H hf)) (lapse_sup H hf)

theorem extended :
    result b c' g' f' dt' ≤ ENNReal.ofReal (constant C) * R₀ := by
  rcases eq_or_ne R₀ ⊤ with h|h
  · rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (constant_one C))).ne']
    exact le_top
  exact recovery H (lt_top_iff_ne_top.mpr h)

omit H in
theorem uniform (C : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ε b : ℝ} {g k : Field} {Q : Mat 3} {S : WithTop ℝ}
      {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}
      (h : NormalizedPrefix C ε g k Q u b),
      R b h.prefix.cap (rotate Q g) u.solution.f u.solution.dt < ⊤ →
      result b h.prefix.cap (rotate Q g) u.solution.f u.solution.dt ≤ ENNReal.ofReal K *
        R b h.prefix.cap (rotate Q g) u.solution.f u.solution.dt :=
  ⟨constant C,constant_one C,fun h => recovery h⟩

end Curvature.Initial.LapseRecovery
