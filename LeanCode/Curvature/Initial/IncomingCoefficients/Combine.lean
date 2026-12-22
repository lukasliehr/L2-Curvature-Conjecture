import Curvature.Initial.IncomingCoefficients.Tilt
import Curvature.Initial.IncomingCoefficients.Volume

/-!
# Combining the graph coefficient bounds

For `st:fd067-2:incoming` the pointwise size uses the trial tilt
constant. The slice and product bounds use the two separate
fourth-norm estimates for the second form.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingCoefficients
open Parabolic.Graph (Field Ambient Plane Label Φ metric normal horizontal)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

def combined (C K L : ℝ) :=
  1 + (8 * L * tiltCost K + 17 * L * (K+1) + 17 * PrefixTilt.connectionCost C * (K+1))

theorem combined_one (C : ℝ) {K L : ℝ} (hk : 1 ≤ K) (hl : 1 ≤ L) :
    1 ≤ combined C K L := by
  have hc := (by norm_num : (0:ℝ) < 450000).trans_le (PrefixTilt.base_le C)
  have := tiltCost_pos hk
  have := zero_lt_one.trans_le hl
  have := zero_lt_one.trans_le hk
  unfold combined
  exact le_add_of_nonneg_right (by positivity)

private theorem fourth_size {x y : ℝ≥0∞} {A K e : ℝ} (ha : 0 ≤ A) (hk : 0 ≤ K) (he : 0 ≤ e)
    (hε : ε ≤ e) (hh : x ≤ ENNReal.ofReal A * (y + ENNReal.ofReal ε))
    (hy : y ≤ ENNReal.ofReal (K*e)) :
    17 * x ≤ ENNReal.ofReal (17 * A * (K+1) * e) := by
  have h := add_le_add hy (ENNReal.ofReal_le_ofReal hε)
  rw [← ENNReal.ofReal_add (by positivity) he,show K*e + e = (K+1)*e by ring] at h
  refine (mul_le_mul_right (hh.trans (mul_le_mul_right h _)) _).trans_eq ?_
  rw [mul_assoc (17:ℝ) A,mul_assoc (17:ℝ),mul_assoc A,ENNReal.ofReal_mul
      (by norm_num : (0:ℝ) ≤ 17),ENNReal.ofReal_ofNat,ENNReal.ofReal_mul ha]

variable {K L : ℝ} (h : TrialPrefix C ε g k Q u b d)
    (hs : d^2 * ε ≤ 1) (hk : 1 ≤ K) (hl : 1 ≤ L)
    (hi : Incoming.Result b h.prefix.cap d ε (rotate Q g) (rotate Q k) u.solution.f u.solution.dt K)
    (hr : PrefixTilt.Result b h.prefix.cap ε Q g u.solution.f u.solution.dt L)

include h hs hk hl hi hr

theorem from_inputs : Result b d ε (rotate Q g) u.solution.f u.solution.dt (combined C K L) := by
  have he := h.positive
  have hp := tiltCost_pos hk
  have hK := zero_lt_one.trans_le hk
  have hL := zero_lt_one.trans_le hl
  have hc := (by norm_num : (0:ℝ) < 450000).trans_le (PrefixTilt.base_le C)
  have ho := zero_lt_one.trans_le (combined_one C hk hl)
  refine ⟨by positivity,?_⟩
  have hh := sup_bound h hk hi hs hl hr
  have ha := (estimates_slices h.measures).trans (fourth_size hL.le hK.le
    (by positivity) (eps_le h) (hr.leaves 4 (.inr rfl)) hi.thetaM4)
  have hb := (estimates_four h.measures).trans (fourth_size hc.le hK.le
    (by positivity) (eps_le h) (fourth_bound h.toNormalizedPrefix) hi.theta4)
  rw [total,add_assoc]
  refine (add_le_add (add_le_add hh ha) hb).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (by positivity))

end Curvature.Initial.IncomingCoefficients
