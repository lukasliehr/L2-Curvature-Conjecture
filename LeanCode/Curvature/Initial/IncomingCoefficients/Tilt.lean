import Curvature.Initial.IncomingCoefficients.Point

/-!
# Size of the tilt input under the trial bounds

Use the original d²ε bound on the derivative of the second form,
before any bootstrap improvement. The two fourth-norm squares are
absorbed using only d²ε ≤ 1.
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


def tiltCost (K : ℝ) := 3 + 2 * K + 2 * K^2

theorem tiltCost_pos {K : ℝ} (hk : 1 ≤ K) : 0 < tiltCost K := by
  have := zero_lt_one.trans_le hk
  unfold tiltCost
  positivity

private theorem total_le {e K : ℝ} (he : 0 ≤ e) (hs : e ≤ 1) (hk : 0 < K) :
    ENNReal.ofReal e + ENNReal.ofReal (K*e) + ENNReal.ofReal (K*e) + ENNReal.ofReal e +
    ENNReal.ofReal e + ENNReal.ofReal (K*e)^2 + ENNReal.ofReal (K*e)^2 ≤
    ENNReal.ofReal (tiltCost K*e) := by
  have hh : (K*e)^2 ≤ K^2*e := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_add he (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) he,
    ← ENNReal.ofReal_add (by positivity) he,← ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by unfold tiltCost; linarith only [hh])

private theorem pair_le {x y z a b : ℝ} (ha : x ≤ 4 * a) (hb : y ≤ 2 * b)
    (hc : a ≤ z) (hd : b ≤ √2 * z) (hz : 0 ≤ z) :
    ENNReal.ofReal x + ENNReal.ofReal y ≤ ENNReal.ofReal (8*z) := by
  have he : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hu : x ≤ 4*z := by linarith
  have hv : y ≤ 4*z := by linarith [mul_le_mul_of_nonneg_right he hz]
  refine (add_le_add (ENNReal.ofReal_le_ofReal hu) (ENNReal.ofReal_le_ofReal hv)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem total_from_fields {K : ℝ} (hk : 1 ≤ K)
    (hi : Incoming.Result b c d ε g k f dt K) (hp : 0 < ε) (hs : d^2 * ε ≤ 1)
    (hd : ε ≤ d^2*ε) (hd' : d*ε ≤ d^2*ε)
    (hH : bulk b g f 2 (thetaLength c g f dt) ≤ ENNReal.ofReal (d^2 * ε))
    (hT : bulk b g f 2 (tangentLength c g f dt) ≤ ENNReal.ofReal (d*ε)) :
    PrefixTilt.T b c ε g f dt ≤ ENNReal.ofReal (tiltCost K * (d^2 * ε)) := by
  have hK := zero_lt_one.trans_le hk
  have ht := ENNReal.ofReal_le_ofReal hd'
  have hc := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hd' hK.le)
  unfold PrefixTilt.T
  refine le_trans ?_ (total_le (by positivity) hs hK)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (ENNReal.ofReal_le_ofReal hd) (Incoming.Result.theta2 hi)) (hi.da2.trans hc)) hH)
    (hT.trans ht)) (ENNReal.pow_le_pow_left hi.theta4))
      (ENNReal.pow_le_pow_left (hi.da4.trans hc))

private theorem sup_from_fields {L Z : ℝ} (hl : 1 ≤ L) (hz : 0 ≤ Z)
    (m : GraphMeasures.Data b (rotate Q g) f dt) (hr : PrefixTilt.Result b c ε Q g f dt L)
    (ht : PrefixTilt.T b c ε (rotate Q g) f dt ≤ ENNReal.ofReal Z) :
    sup b (rotate Q g) f dt ≤ ENNReal.ofReal (8*(L*Z)) := by
  have hL := zero_lt_one.trans_le hl
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal hz] at he
  have hh := mul_le_mul_of_nonneg_left he hL.le
  refine iSup₂_le fun w hw => ?_
  rw [← ofReal_norm,← ofReal_norm]
  refine pair_le (A_norm m hw) (B_norm m hw) ((hr.metric w hw).trans hh)
    ((hr.euclidean w hw).trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left ((hr.normal w hw).trans hh) (Real.sqrt_nonneg _)

variable (h : TrialPrefix C ε g k Q u b d)
include h

theorem eps_le : ε ≤ d^2 * ε := by
  have he := h.positive
  exact le_mul_of_one_le_left he.le (one_le_pow₀ (one_le_two.trans h.size))

theorem trial_le : d * ε ≤ d^2 * ε :=
  mul_le_mul_of_nonneg_right (by nlinarith [h.size]) h.positive.le

theorem tangent :
    bulk b (rotate Q g) u.solution.f 2 (tangentLength h.prefix.cap (rotate Q g) u.solution.f u.solution.dt) ≤ ENNReal.ofReal (d*ε) :=
  le_add_self.trans (le_self_add.trans h.low_le)

variable {K L : ℝ} (hk : 1 ≤ K)
    (hi : Incoming.Result b h.prefix.cap d ε (rotate Q g) (rotate Q k) u.solution.f u.solution.dt K)
    (hs : d^2*ε ≤ 1)
include hk hi hs

theorem tilt : PrefixTilt.T b h.prefix.cap ε (rotate Q g) u.solution.f u.solution.dt ≤
    ENNReal.ofReal (tiltCost K * (d^2 * ε)) := by
  exact total_from_fields hk hi h.positive hs (eps_le h) (trial_le h) h.high_le (tangent h)

variable (hl : 1 ≤ L) (hr : PrefixTilt.Result b h.prefix.cap ε Q g u.solution.f u.solution.dt L)
include hl hr

theorem sup_bound : sup b (rotate Q g) u.solution.f u.solution.dt ≤ ENNReal.ofReal (8*L*tiltCost K * (d^2*ε)) := by
  have hp := h.positive
  have hK := tiltCost_pos hk
  rw [mul_assoc,mul_assoc]
  exact sup_from_fields hl (by positivity) h.measures hr (tilt h hk hi hs)

end Curvature.Initial.IncomingCoefficients
