import Curvature.Initial.ForcedStrip.Second.Absorption
import Curvature.Initial.ForcedStrip.SecondNormal

/-!
# Choosing the second comparison size

Theorem 49.27 (`st:initial-angular:second-theorem`). The finite
comparison size in the second lapse estimate may depend on the
given fields. The threshold is chosen before those fields. Both
ordinary and essential traces will use this same choice.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.Second
open Angular (Sphere)
open Parabolic.Graph (Field)
open Phase (coordinate)
open Norms (mixedComponents stripSup leafH timeSup)
open Low (vectorSize)
open SecondNormal (error)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

def c (CL : ℝ) :=
  max (SecondNormal.constant CL) (SecondLapse.constant CL * (1 + 2 * SecondNormal.constant CL))

def threshold (CL : ℝ) :=
  min (First.threshold CL) (min (2 * factor (c CL))⁻¹ (min (4*CL)⁻¹ (8*CL^2)⁻¹))

variable {CL ε : ℝ} {τ : Types} {g k : Field} {F : Phase} {w : Sphere}
  (H : Datum τ CL ε g k F) (hε : ε ≤ threshold CL) (d : Direction w)

theorem c_one (CL : ℝ) : 1 ≤ c CL :=
  (SecondNormal.constant_one CL).trans (le_max_left ..)

theorem factor_pos (CL : ℝ) : 0 < factor (c CL) := by
  have hc := zero_lt_one.trans_le (c_one CL)
  unfold factor
  positivity

theorem threshold_mem (hc : 1 ≤ CL) :
    threshold CL ∈ Ioc (0:ℝ) (min (First.threshold CL) (min (4*CL)⁻¹ (8*CL^2)⁻¹)) := by
  have hl := zero_lt_one.trans_le hc
  have ht := (First.threshold_mem hc).1
  have hf := factor_pos CL
  exact ⟨by unfold threshold; positivity,min_le_min le_rfl (min_le_right ..)⟩

theorem first (hε : ε ≤ threshold CL) : ε ≤ First.threshold CL :=
  (le_min_iff.mp hε).1

def comparison (F : Phase) (w : Sphere) (g : Field) (d : Direction w) (CL : ℝ) :=
  (1 + 2 * SecondNormal.constant CL) * (1 + total F w g d).toReal

local notation "R" => total F w g d
local notation "Z" => F.Z w g d
local notation "Y" => F.Z₂ w g d
local notation "A" => F.A₂ w g d
local notation "T" => F.secondThetaSize w g d
local notation "δ" => ENNReal.ofReal ε
local notation "C" => ENNReal.ofReal (c CL)
local notation "B" => ENNReal.ofReal (SecondNormal.constant CL)
local notation "M" => comparison F w g d CL

include H

theorem comparison_eq :
    ENNReal.ofReal M = (1 + 2 * B) * (1 + R) := by
  have hb := zero_lt_one.trans_le (SecondNormal.constant_one CL)
  have hr := finite H d
  rw [comparison,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hr⟩).ne,
    ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]

include hε

theorem size : SecondLapse.Size F g w d M := by
  obtain ⟨hz,ht,_⟩ := SecondNormal.estimate H (first hε) d
  rw [SecondLapse.Size,comparison_eq H d]
  exact data (ENNReal.ofReal_le_one.mpr H.ambient.unit) (normal_le F w g d)
    (le_self_add.trans hz) ht

omit hε in
theorem lapse_factor :
    ENNReal.ofReal (SecondLapse.constant CL) * δ * ENNReal.ofReal M ≤ C * δ * (1+R) := by
  have hb := zero_lt_one.trans_le (SecondNormal.constant_one CL)
  have ha := SecondLapse.constant_pos H.ambient.constant
  have he := ENNReal.ofReal_le_ofReal (show SecondLapse.constant CL *
    (1+2*SecondNormal.constant CL) ≤ c CL from le_max_right ..)
  rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at he
  rw [comparison_eq H d]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_left (mul_le_mul_left he δ) (1+R))

theorem total_and_error :
    R + error F w g d ≤ ENNReal.ofReal (factor (c CL)) * δ * (1+R) := by
  have ha := (SecondLapse.closure H (first hε) (size H hε d)).trans (lapse_factor H d)
  have ht := (SecondNormal.estimate H (first hε) d).2.2
  have hb : B ≤ C := ENNReal.ofReal_le_ofReal (le_max_left ..)
  have hc := zero_lt_one.trans_le (c_one CL)
  rw [factor,ENNReal.ofReal_mul hc.le,ENNReal.ofReal_add hc.le (by norm_num),ENNReal.ofReal_ofNat]
  exact combine ha (ht.trans (mul_le_mul_left hb _))

theorem total_bound : 1 + R ≤ 2 :=
  absorb (finite H d) (factor_pos CL) (le_min_iff.mp (le_min_iff.mp hε).2).1
    (le_self_add.trans (total_and_error H hε d))

theorem small :
    R + error F w g d ≤ 2 * ENNReal.ofReal (factor (c CL)) * δ :=
  (total_and_error H hε d).trans ((mul_le_mul_right (total_bound H hε d) _).trans_eq
    (by ring))

end Curvature.Initial.ForcedStrip.Second
