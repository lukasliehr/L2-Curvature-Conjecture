import Curvature.Initial.PrefixGeometry.Height

/-!
# Improved bulk and trace sizes for the spatial geometry

For `st:fd067-2:geometry`, apply the two given sums separately.
The original frame and tilt estimates use the first sum, and
the volume and ordinary slice bounds of the connection use the
second sum with the three copies of ε retained.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PrefixGeometry
open Parabolic.Graph (Field Ambient Plane Label Φ metric weight slope)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup normalError pointError Geometry geometricSum BγSize)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
open Parabolic.Graph (form_N form_N_self form_N_vertical W_pos)
open Continuity (length)

def bulkSize (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  bulk b g f 2 (thetaSize c g f dt) + bulk b g f 2 (gradLength c g f dt) +
    bulk b g f 2 (thetaLength c g f dt) + bulk b g f 2 (tangentLength c g f dt) +
    bulk b g f 4 (thetaSize c g f dt) ^ 2 + bulk b g f 4 (gradLength c g f dt) ^ 2

def traceSize (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  bulk b g f 6 (thetaSize c g f dt) + leafSup b g f 2 (thetaSize c g f dt) +
    leafSup b g f 4 (thetaSize c g f dt) + bulk b g f ⊤ (fun w => a g f dt w - 1)

def allowance (L B : ℝ) := 20 * (L * (1+B)) + 10*B

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

variable {L B : ℝ} (hl : 1 ≤ L) (hb : 1 ≤ B)

include hl hb in
theorem allowance_le : L * (1+B) ≤ allowance L B := by
  unfold allowance
  nlinarith

include hl hb in
theorem allowance_one : 1 ≤ allowance L B :=
  hl.trans ((le_mul_of_one_le_right (zero_le_one.trans hl)
    (le_add_of_nonneg_right (zero_le_one.trans hb))).trans (allowance_le hl hb))

include hl hb in
theorem below : L ≤ allowance L B :=
  (le_mul_of_one_le_right (zero_le_one.trans hl)
    (le_add_of_nonneg_right (zero_le_one.trans hb))).trans (allowance_le hl hb)

theorem T_eq : PrefixTilt.T b c ε g f dt = ENNReal.ofReal ε + bulkSize b c g f dt := by
  simp only [PrefixTilt.T,bulkSize,add_assoc]

variable (he : 0 < ε) (h : PrefixTilt.Result b c ε Q g f dt L)
    (h₁ : bulkSize b c (rotate Q g) f dt ≤ ENNReal.ofReal (B*ε))
    (h₂ : traceSize b c (rotate Q g) f dt ≤ ENNReal.ofReal (B*ε))

include he hb h₁ in
theorem T_le : PrefixTilt.T b c ε (rotate Q g) f dt ≤ ENNReal.ofReal ((1+B)*ε) := by
  have hp := zero_lt_one.trans_le hb
  rw [T_eq,add_mul,one_mul,ENNReal.ofReal_add he.le (by positivity)]
  exact add_le_add le_rfl h₁

include hl hb he h h₁ in
theorem geometric :
    geometricSum b c Q g f dt ≤ ENNReal.ofReal (allowance L B * ε) := by
  have hp := zero_lt_one.trans_le hl
  refine h.geometric.trans ((mul_le_mul_right (T_le hb he h₁) _).trans ?_)
  rw [← ENNReal.ofReal_mul hp.le,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (allowance_le hl hb) he.le)

include hl hb he h₁ in
theorem scalar :
    L * (PrefixTilt.T b c ε (rotate Q g) f dt).toReal ≤ L * (1+B) * ε := by
  have hp := zero_lt_one.trans_le hb
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hl)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (T_le hb he h₁)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

include hl hb he h h₂ in
theorem connection :
    BγSize (rotate Q g) f b ≤ ENNReal.ofReal (allowance L B * ε) := by
  have hh := add_le_add h.six (add_le_add (h.leaves 2 (.inl rfl)) (h.leaves 4 (.inr rfl)))
  let t := thetaSize c (rotate Q g) f dt
  let G := rotate Q g
  let R := bulk b G f 6 t + leafSup b G f 2 t + leafSup b G f 4 t
  have hu : R ≤ ENNReal.ofReal (B*ε) := le_self_add.trans h₂
  refine hh.trans (le_trans (b := ENNReal.ofReal L * (R+3*ENNReal.ofReal ε)) ?_ ?_)
  · unfold R G t
    ring_nf
    exact le_rfl
  have hL := zero_lt_one.trans_le hl
  have hB := zero_lt_one.trans_le hb
  refine (mul_le_mul_right (add_le_add hu le_rfl) _).trans ?_
  rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hL.le,
    ← add_mul,← mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by unfold allowance; nlinarith) he.le)

end Curvature.Initial.PrefixGeometry
