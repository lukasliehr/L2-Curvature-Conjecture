import Curvature.Initial.HeatRecovery.SecondNorm

/-!
# Recovering the eight lapse quantities

For `st:fd067-2:heat-q`, combine the order-zero parabolic estimate
with the normal lapse test on the very same prefix. The products
with the first derivatives cost d³ε² and d²ε². Both are absorbed
in L without dividing by the size of the datum.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HeatRecovery
open Parabolic.Graph (Field Ambient Label Plane Φ speed)
open Continuity (times box Prefix bulk leafSup a gradLength tangentLength thetaLength Na tensorLength)
open SpatialBounds (thetaSize vSharp vLength DvLength DqLength D2aLength)
open NormalLapseEstimate (L R₀)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C CD ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label} {s : ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (Local.rotate Q g) (Local.rotate Q k) S}

open SpatialBounds (NvLength)

def total (b c : ℝ) (g : Field) (f dt : Label → ℝ) :=
  leafSup b g f 2 (deviation g f dt) + leafSup b g f 2 (gradLength c g f dt) +
  bulk b g f 2 (tangentLength c g f dt) + bulk b g f ⊤ (deviation g f dt) +
  bulk b g f 2 (DqLength c g f dt) + bulk b g f 2 (NvLength c g f dt) +
  leafSup b g f 4 (vLength c g f dt) + bulk b g f 6 (vLength c g f dt)

def recoveryCost (C R : ℝ) := 96 * heatCost C + R + secondCost C + R +
  (IncomingAll.constant C)^2 + (IncomingAll.constant C)^2

def allowance (C R : ℝ) :=
  1 + |8 * heatCost C| + |R| + |LapseRecovery.constant C * recoveryCost C R|

theorem allowance_one (C R : ℝ) : 1 ≤ allowance C R := by
  unfold allowance
  linarith [abs_nonneg (8 * heatCost C),abs_nonneg R,abs_nonneg (LapseRecovery.constant C * recoveryCost C R)]

private theorem arithmetic {A d ε : ℝ} (ha : 1 ≤ A) (hd : 1 ≤ d) (he : 0 ≤ ε) :
    ENNReal.ofReal (A * (d^2 * ε)) * ENNReal.ofReal (A * (d * ε)) ≤
      ENNReal.ofReal (A^2 * L d ε) ∧
    ENNReal.ofReal (A * (d * ε))^2 ≤ ENNReal.ofReal (A^2 * L d ε) := by
  have ha' := zero_lt_one.trans_le ha
  have hd' := zero_lt_one.trans_le hd
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow (by positivity)]
  constructor
  · exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (higher (n := 3) (by decide) hd he) (sq_nonneg A)))
  exact ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (higher (n := 2) (by decide) hd he) (sq_nonneg A)))

private theorem collect {C R E : ℝ} (hc : 1 ≤ C) (hr : 1 ≤ R) (he : 0 ≤ E) :
    ENNReal.ofReal (96 * heatCost C * E) + ENNReal.ofReal (R * E) +
    ENNReal.ofReal (secondCost C * E) + ENNReal.ofReal (R * E) +
    ENNReal.ofReal (IncomingAll.constant C ^ 2 * E) +
    ENNReal.ofReal (IncomingAll.constant C ^ 2 * E) = ENNReal.ofReal (recoveryCost C R * E) := by
  have ht := heatCost_pos hc
  have h₂ := secondCost_pos hc
  have hr' := zero_lt_one.trans_le hr
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by unfold recoveryCost; ring)

private theorem add_budget {C R E : ℝ} (hc : 1 ≤ C) (hr : 1 ≤ R) (he : 0 ≤ E) :
    ENNReal.ofReal (8*heatCost C*E) + ENNReal.ofReal (R*E) +
      ENNReal.ofReal (LapseRecovery.constant C) * ENNReal.ofReal (recoveryCost C R * E) ≤
      ENNReal.ofReal (allowance C R * E) := by
  have ht := heatCost_pos hc
  have h₂ := secondCost_pos hc
  have hr' := zero_lt_one.trans_le hr
  have hl := zero_lt_one.trans_le (LapseRecovery.constant_one C)
  have hp : 0 ≤ recoveryCost C R := by unfold recoveryCost; positivity
  rw [← ENNReal.ofReal_mul hl.le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc,← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (by unfold allowance; linarith [le_abs_self (8*heatCost C),le_abs_self R,
      le_abs_self (LapseRecovery.constant C * recoveryCost C R)]) he

private theorem rearrange {a b c d e f g h i : ℝ≥0∞} (hf : f ≤ i) :
    a + b + c + d + e + f + g + h ≤ a + e + (b + c + i + g + h + d) :=
  (add_le_add (add_le_add (add_le_add le_rfl hf) le_rfl) le_rfl).trans_eq (by ac_rfl)

variable (H : TrialPrefix C ε g k Q u b d)
local notation "g'" => Local.rotate Q g
local notation "k'" => Local.rotate Q k
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap

include H
local notation "θ" => thetaSize c' g' f' dt'
local notation "da" => gradLength c' g' f' dt'
local notation "v'" => vLength c' g' f' dt'
local notation "p'" => deviation g' f' dt'
local notation "K" => IncomingAll.constant C
local notation "μ" => volume.restrict (box b)

variable {R : ℝ} (hr : 1 ≤ R) (hs : d^2 * ε ≤ StripParabolic.smallness C)
    (hn : NormalLapseEstimate.Result b H.prefix.cap d ε (Local.rotate Q g) u.solution.f u.solution.dt R)

include hr hs hn

theorem recovery_bound :
    LapseRecovery.R b c' g' f' dt' ≤ ENNReal.ofReal (recoveryCost C R * L d ε) := by
  have hI := (IncomingAll.estimates H (hs.trans (StripParabolic.smallness_mem C).2)).spatial
  obtain ⟨h₁,h₂⟩ := arithmetic (factor_one C) (one_le_two.trans H.size) H.positive.le
  rw [← collect H.constant hr (L_nonneg d H.positive.le)]
  have hp := (mul_le_mul' hI.theta4 hI.da4).trans h₁
  have hh := (pow_le_pow_left₀ zero_le hI.da4 2).trans h₂
  unfold LapseRecovery.R
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_) ?_
  · exact v_trace H hs
  · exact hn.qM2
  · exact d2a_bound H hs
  · exact hn.Dq2
  · exact hp
  · exact hh

theorem from_normal : total b c' g' f' dt' ≤ ENNReal.ofReal (allowance C R * L d ε) := by
  have hu := (LapseRecovery.extended H.toNormalizedPrefix).trans
    (mul_le_mul_right (recovery_bound H hr hs hn) _)
  have he : total b c' g' f' dt' ≤ leafSup b g' f' 2 p' + bulk b g' f' 2 (DqLength c' g' f' dt') +
      LapseRecovery.result b c' g' f' dt' := by
    unfold total LapseRecovery.result
    exact rearrange (Nv_bulk H)
  exact he.trans ((add_le_add (add_le_add (lapse_bound H hs) hn.Dq2) hu).trans
    (add_budget H.constant hr (L_nonneg d H.positive.le)))

end Curvature.Initial.HeatRecovery
