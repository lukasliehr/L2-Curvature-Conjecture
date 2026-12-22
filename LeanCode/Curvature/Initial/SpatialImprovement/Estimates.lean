import Curvature.Initial.SpatialImprovement.Norms

/-!
# Improved spatial bounds on a trial prefix

Assemble the incoming estimate, the derivative and Gauss
estimates and the eight heat norms on this very prefix.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SpatialImprovement
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Continuity (times box frame Prepared)
open RicciCoordinates (Mat form field)
open Local (rotate)
open Sobolev (axis)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false


open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength low high Na)
open SpatialBounds (thetaSize vLength DqLength NvLength NormBounds Bounds)
open HeatRecovery (total)
open PrefixGeometry (bulkSize traceSize)

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => rotate Q g
local notation "k'" => rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H

theorem from_heat (h : Rates (constant C CD) d ε) (hs : d^2 * ε ≤ threshold C CD)
    (ht : total b c' g' f' dt' ≤ ENNReal.ofReal (HeatRecovery.constant C CD * ((1+d^4*ε)*ε))) :
    Bounds b c' Q g f' dt' ε d (d^3) (PrefixGeometry.constant C (d^3)) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  obtain ⟨hg,hθ⟩ := TrialCurvature.estimates H (le_min_iff.mp h₂).1
  have hd := zero_lt_one.trans_le h.d_one
  have he := h.positive
  have hA := zero_le_one.trans h.lower
  have hb : 1 ≤ d^3 := one_le_pow₀ h.d_one
  have hi := IncomingAll.enlarge (IncomingAll.estimates H h₁).spatial hd.le he.le (incoming_le C CD)
  have hh := ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (heat_le C CD)
    h.heat_linear (by positivity) hA))
  have hk := hθ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (curvature_le C CD)
    h.curvature_linear (by positivity) hA))
  obtain ⟨hl,ha,hT,hinf,hDq,hNv,hv₄,hv₆⟩ := HeatRecovery.terms hh
  have hda := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (show d ≤ d^2 by nlinarith only [h.d_one]) he.le) hA)
  have hd₂ := hi.da2.trans hda
  have hd₄ := hi.da4.trans hda
  refine ⟨he.le,hd,by positivity,zero_lt_one.trans_le (PrefixGeometry.constant_one C hb),
    ⟨low_bound h ht hg,high_bound h hθ,?_,?_,?_⟩,PrefixGeometry.geometry hb H.toNormalizedPrefix ?_ ?_⟩
  · exact h.five hinf ha hT hk hi.thetaM2
  · exact h.five hi.thetaM4 hv₄ ((q_four H).trans hd₄) hi.theta6 hv₆
  · exact h.three hNv hDq hl
  · exact h.squares hi.theta2 hd₂ hk hT hi.theta4 hd₄
  · exact h.four hi.theta6 hi.thetaM2 hi.thetaM4 hinf

end Curvature.Initial.SpatialImprovement
