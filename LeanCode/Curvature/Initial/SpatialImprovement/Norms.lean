import Curvature.Initial.SpatialImprovement.Constants

/-!
# The two strict improvements and the three spatial norm sums

All linear terms of the geometry input and all three spatial sums
are controlled by the same five-term estimate. The two squares in
the geometry input are handled separately.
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

namespace Rates

variable {A : ℝ} (h : Rates A d ε)
local notation "M" => ENNReal.ofReal (A * (d^2 * ε))
local notation "B" => ENNReal.ofReal (d^3 * ε)
include h

theorem three {u v w : ℝ≥0∞} (hu : u ≤ M) (hv : v ≤ M) (hw : w ≤ M) :
    u+v+w ≤ B := by
  refine (add_le_add (add_le_add hu hv) hw).trans (le_trans ?_ h.ext_linear)
  exact (le_self_add (b := M + M)).trans_eq (by ring)

theorem four {u v w x : ℝ≥0∞} (hu : u ≤ M) (hv : v ≤ M) (hw : w ≤ M) (hx : x ≤ M) :
    u+v+w+x ≤ B := by
  refine (add_le_add (add_le_add (add_le_add hu hv) hw) hx).trans (le_trans ?_ h.ext_linear)
  exact (le_self_add (b := M)).trans_eq (by ring)

theorem five {u v w x y : ℝ≥0∞} (hu : u ≤ M) (hv : v ≤ M) (hw : w ≤ M) (hx : x ≤ M)
    (hy : y ≤ M) : u+v+w+x+y ≤ B := by
  refine (add_le_add (add_le_add (add_le_add (add_le_add hu hv) hw) hx) hy).trans
    (le_trans ?_ h.ext_linear)
  exact le_of_eq (by ring)

theorem squares {u v w x y z : ℝ≥0∞} (hu : u ≤ M) (hv : v ≤ M) (hw : w ≤ M) (hx : x ≤ M)
    (hy : y ≤ M) (hz : z ≤ M) : u+v+w+x+y^2+z^2 ≤ B := by
  have ha := zero_lt_one.trans_le h.lower
  have he := h.positive
  have hsq : M^2 ≤ ENNReal.ofReal (A^2 * ε) := by
    rw [← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal h.square
  rw [add_assoc (_+x)]
  refine le_trans ?_ h.ext_budget
  rw [two_mul]
  refine add_le_add ?_ (add_le_add ((pow_le_pow_left₀ (by simp) hy 2).trans hsq)
    ((pow_le_pow_left₀ (by simp) hz 2).trans hsq))
  refine (add_le_add (add_le_add (add_le_add hu hv) hw) hx).trans ?_
  exact (le_self_add (b := M)).trans_eq (by ring)

end Rates

private theorem reorder {x y z u v w i j : ℝ≥0∞} :
    x+y+u+z ≤ x+y+z+u+v+w+i+j := by
  rw [add_right_comm (x+y) u z]
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))

theorem low_le :
    low b c g f dt ≤ total b c g f dt + bulk b g f 2 (Continuity.gauss g f) :=
  add_le_add reorder le_rfl

theorem low_bound (h : Rates (constant C CD) d ε)
    (ht : total b c g f dt ≤ ENNReal.ofReal (HeatRecovery.constant C CD * ((1+d^4*ε)*ε)))
    (hg : bulk b g f 2 (Continuity.gauss g f) ≤
      ENNReal.ofReal (TrialCurvature.constant C * ((1+d^4*ε)*ε))) :
    low b c g f dt ≤ ENNReal.ofReal (1/2 * d * ε) := by
  have h₁ := HeatRecovery.constant_one C CD
  have h₂ := TrialCurvature.constant_one C
  have he := h.positive
  refine low_le.trans ((add_le_add ht hg).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul]
  exact ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (heat_curvature_le ..) (by positivity)).trans h.heat)

theorem high_bound (h : Rates (constant C CD) d ε)
    (ht : bulk b g f 2 (thetaLength c g f dt) ≤
      ENNReal.ofReal (TrialCurvature.constant C * ((d+d^4*ε)*ε))) :
    high b c g f dt ≤ ENNReal.ofReal (1/4 * d^2 * ε) := by
  have hd := h.d_one
  have he := h.positive
  exact ht.trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (curvature_le ..) (by positivity)).trans h.curvature))

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => rotate Q g
local notation "k'" => rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H

theorem q_four : bulk b g' f' 4 (Na c' g' f' dt') ≤ bulk b g' f' 4 (gradLength c' g' f' dt') := by
  apply eLpNorm_mono_ae_real
  filter_upwards [ae_restrict_mem H.prefix.closed_region.measurableSet] with x hx
  exact LapseRecovery.q_le H.toNormalizedPrefix (Parabolic.Graph.labels_mem hx)

end Curvature.Initial.SpatialImprovement
