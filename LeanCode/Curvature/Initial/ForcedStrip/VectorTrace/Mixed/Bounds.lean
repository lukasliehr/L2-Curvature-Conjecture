import Curvature.Initial.ForcedStrip.VectorTrace.Mixed.Vector

/-!
# Weighted mixed estimates for the fields and their correction

Proposition 49.20 (`st:initial-angular:vector-trace-prop`). All
constants are fixed in terms of the strip constant alone. The scale
multiplying the mixed norms is preserved on the normal row, the
endomorphism and the undifferentiated vector.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label)
open RicciCoordinates (form field)
open Continuity (frame times box length)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH)
open Low (symbolLength vectorSize)
open Sobolev (sum_coord_axis axis)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2} {B : Ambient → AmbientTensor 1 1}
    {c x : Ambient} {s : ℝ}

def mixedDerivativeCost (CL : ℝ) : ℝ := 216 * (CL ^ 2 + 6 * cost CL)

def mixedCost (CL : ℝ) : ℝ := 300 * (1 + mixedDerivativeCost CL) + 1

theorem mixedDerivativeCost_nonneg (hc : 1 ≤ CL) : 0 ≤ mixedDerivativeCost CL := by
  have hh := zero_lt_one.trans_le hc
  unfold mixedDerivativeCost cost
  positivity

theorem mixedCost_one (hc : 1 ≤ CL) : 1 ≤ mixedCost CL := by
  have h := mixedDerivativeCost_nonneg hc
  unfold mixedCost
  exact le_add_of_nonneg_left (by positivity)

namespace Mixed

variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
    (h : Fields F g w V T B c ε)

local notation "δ" => ENNReal.ofReal ε
local notation "D₀" => D F g w V T B c ε
local notation "P" => F.vectorPLength g w V
local notation "G" => rows F g w V
local notation "C" => correction g V
local notation "Y" => magnitude g (normalForm F g w T)
local notation "U" => magnitude g T
local notation "Z" => magnitude g B
local notation "L" => mixedLp F g w 2 4

theorem weighted_base (F : Phase) (g : Field) (w : Sphere)
    (V : Ambient → Ambient) (T : Ambient → AmbientTensor 0 2)
    (B : Ambient → AmbientTensor 1 1) (c : Ambient) (ε : ℝ) :
    ENNReal.ofReal ε * (‖c‖ₑ + M F w V c) ≤ D F g w V T B c ε := by
  rw [mul_add,D]
  exact add_le_add_left ((mul_le_mul_right (le_self_add.trans le_self_add) _).trans
    le_add_self) _

include H h

theorem weighted_sup :
    δ * Norms.stripSup F w (fun x => ‖V x‖) ≤ 3 * ENNReal.ofReal (cost CL) * D₀ := by
  have hv : Norms.stripSup F w (fun x => ‖V x‖) ≤
      3 * (ENNReal.ofReal (cost CL) * (‖c‖ₑ + M F w V c)) :=
    iSup₂_le fun x hx => by rw [enorm_norm]; exact Bulk.vector_bound H h hx
  refine (mul_le_mul_right hv _).trans (le_trans ?_
    (mul_le_mul_right (weighted_base F g w V T B c ε) _))
  exact le_of_eq (by ring)

include hsmall

theorem weighted_derivative :
    δ * L P ≤ ENNReal.ofReal (mixedDerivativeCost CL) * D₀ := by
  have hp := LapseMultipliers.tangent_continuous H h.regular
  have hg := rows_continuous H h.regular
  have hc := correction_continuous H h.regular
  have hv : L P ≤ ENNReal.ofReal 216 * L (G + C) := by
    refine mono H hp (hg.add hc) ?_
    intro x hx
    rw [Pi.add_apply,Real.norm_of_nonneg (show 0 ≤ P x from Real.sqrt_nonneg _),
      Real.norm_of_nonneg (add_nonneg (rows_nonneg F g w V x)
        (show 0 ≤ C x from mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    exact vector_bound H h.regular hx
  have hr : δ * L G ≤ ENNReal.ofReal CL ^ 2 * D₀ := by
    refine (mul_le_mul_right (rows_bound H h.regular c) _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right le_add_self _
  have hf : δ * L C ≤ 6 * ENNReal.ofReal (cost CL) * D₀ := by
    refine (mul_le_mul_right (correction_bound H hsmall h) _).trans (le_trans ?_
      (mul_le_mul_right (weighted_base F g w V T B c ε) _))
    exact le_of_eq (by ring)
  refine (mul_le_mul_right (hv.trans (mul_le_mul_right (add H hg hc) _)) _).trans ?_
  have hCL := zero_lt_one.trans_le H.ambient.constant
  have hk : 0 ≤ cost CL := by unfold cost; positivity
  rw [mul_left_comm,mul_add,mixedDerivativeCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 216),
    ENNReal.ofReal_add (sq_nonneg _) (by positivity),ENNReal.ofReal_pow hCL.le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat,mul_assoc,add_mul]
  exact mul_le_mul_right (add_le_add hr hf) _

theorem tensor_mixed (hu : ContinuousOn U (F.S w)) (hy : ContinuousOn Y (F.S w))
    (hz : ContinuousOn Z (F.S w)) :
    δ * L U ≤ ENNReal.ofReal 300 * ((1 + ENNReal.ofReal (mixedDerivativeCost CL)) * D₀) := by
  have hp := LapseMultipliers.tangent_continuous H h.regular
  have ht : L U ≤ ENNReal.ofReal 300 * L (Y + Z + P) := by
    refine mono H hu ((hy.add hz).add hp) ?_
    intro x hx
    rw [Pi.add_apply,Pi.add_apply,Real.norm_of_nonneg (show 0 ≤ U x from Norms.length_nonneg _ _),
      Real.norm_of_nonneg (add_nonneg (add_nonneg (show 0 ≤ Y x from Norms.length_nonneg _ _)
        (show 0 ≤ Z x from Norms.length_nonneg _ _)) (show 0 ≤ P x from Real.sqrt_nonneg _))]
    exact tensor_bound H h hx
  have hb : δ * (L Y + L Z) ≤ D₀ := by
    have hh : L Y + L Z ≤ ‖c‖ₑ + L Y + L Z := add_le_add_left le_add_self _
    exact (mul_le_mul_right hh δ).trans (le_add_self.trans le_self_add)
  refine (mul_le_mul_right (ht.trans (mul_le_mul_right
    ((add H (hy.add hz) hp).trans (add_le_add_left (add H hy hz) _)) _)) _).trans ?_
  rw [mul_left_comm,mul_add,add_mul,one_mul]
  exact mul_le_mul_right (add_le_add hb (weighted_derivative H hsmall h)) _

theorem bound_of_continuous (hu : ContinuousOn U (F.S w)) (hy : ContinuousOn Y (F.S w))
    (hz : ContinuousOn Z (F.S w)) :
    δ * (L U + L Z) ≤ ENNReal.ofReal (mixedCost CL) * D₀ := by
  have hd := mixedDerivativeCost_nonneg H.ambient.constant
  have hb : δ * L Z ≤ D₀ :=
    (mul_le_mul_right le_add_self _).trans (le_add_self.trans le_self_add)
  rw [mul_add,mixedCost,ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 300),
    ENNReal.ofReal_add zero_le_one hd,ENNReal.ofReal_one,add_mul,one_mul,mul_assoc]
  exact add_le_add (tensor_mixed H hsmall h hu hy hz) hb

end Mixed
end Curvature.Initial.ForcedStrip.VectorTrace
