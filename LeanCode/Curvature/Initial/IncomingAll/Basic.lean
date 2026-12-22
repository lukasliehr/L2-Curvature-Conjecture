import Curvature.Initial.IncomingCoefficients.Combine
import Curvature.Initial.IncomingMultipliers

/-!
# One bound for the incoming estimates

Lemma `st:fd067-2:incoming`. Combine the three estimates at the
same trial parameter and threshold. The matrix and drift actions
retain the factor d²ε after enlarging the common constant.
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

structure Result (b c d ε : ℝ) (g k : Field) (f dt : Label → ℝ) (K : ℝ) : Prop where
  spatial : Incoming.Result b c d ε g k f dt K
  coefficients : IncomingCoefficients.Result b d ε g f dt K
  multipliers : IncomingMultipliers.Result b d ε g f dt K

def common (D L : ℝ) := max D (max L (IncomingMultipliers.cost D L))

theorem common_one (D L : ℝ) : 1 ≤ common D L :=
  (IncomingMultipliers.cost_one D L).trans ((le_max_right ..).trans (le_max_right ..))

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

theorem enlarge {K J : ℝ} (hi : Incoming.Result b c d ε g k f dt K)
    (hd : 0 ≤ d) (he : 0 ≤ ε) (h : K ≤ J) : Incoming.Result b c d ε g k f dt J := by
  have ha := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h he)
  have hb := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (mul_nonneg hd he))
  have hc := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg d) he))
  exact ⟨hi.k.trans ha,hi.theta.trans hc,hi.lapse.trans hb,
    fun s hs i j => (hi.theta_half s hs i j).trans hc,
    fun s hs i => (hi.v_half s hs i).trans hb,
    fun s hs i j l => (hi.metric_half s hs i j l).trans ha⟩

theorem from_inputs {D L : ℝ} (h : TrialPrefix C ε g k Q u b d) (hs : d^2 * ε ≤ 1)
    (hi : Incoming.Result b h.prefix.cap d ε (rotate Q g) (rotate Q k) u.solution.f u.solution.dt D)
    (hc : IncomingCoefficients.Result b d ε (rotate Q g) u.solution.f u.solution.dt L) :
    Result b h.prefix.cap d ε (rotate Q g) (rotate Q k) u.solution.f u.solution.dt (common D L) := by
  have he := h.positive.le
  have hd : 0 ≤ d := by linarith [h.size]
  have hl : L ≤ common D L := (le_max_left ..).trans (le_max_right ..)
  have hj := mul_le_mul_of_nonneg_right hl (mul_nonneg (sq_nonneg d) he)
  exact ⟨enlarge hi hd he (le_max_left ..),
    ⟨hc.positive.trans hj,hc.bound.trans (ENNReal.ofReal_le_ofReal hj)⟩,
    (IncomingMultipliers.from_inputs h hs hi hc).enlarge he
      ((le_max_right ..).trans (le_max_right ..))⟩

end Curvature.Initial.IncomingAll
