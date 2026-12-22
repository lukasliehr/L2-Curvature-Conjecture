import Curvature.Initial.ForcedStrip.SecondNormal.Multiplier.Rows
import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Inputs

/-!
# Tangential part of the second normal variation

In `st:initial-angular:Z-bounds`, estimate the covariant first
derivative by its Cartesian rows and their connection correction.
The second norm on every leaf and mixed fourth norm on the graph
have one common constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times)
open Norms (timeMeasure timeLp timeSup leafLp mixedLp stripSup stripLp leafH mixedH horizontal)
open Phase (coordinate)
open Low (vectorSize symbolLength)
open VectorTrace (M cost)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

namespace Multiplier
open VectorTrace.Mixed (rows correction rows_continuous correction_continuous vector_bound)
open Forcing (MixedEstimate)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)
local notation "Z" => F.Z w g d
local notation "Y" => F.Z₂ w g d
local notation "L" => ENNReal.ofReal CL
local notation "K" => ENNReal.ofReal (cost CL)
local notation "δ" => ENNReal.ofReal ε

def tangentCost (CL : ℝ) := 216 * (36 * CL + CL^2 + 6 * cost CL * CL)

theorem cost_pos (hCL : 1 ≤ CL) : 0 < cost CL := by
  have hc := zero_lt_one.trans_le hCL
  unfold cost
  positivity

theorem tangentCost_pos (hCL : 1 ≤ CL) : 0 < tangentCost CL := by
  have hc := zero_lt_one.trans_le hCL
  have hk := cost_pos hCL
  unfold tangentCost
  positivity

theorem tangentCost_eq (hCL : 1 ≤ CL) :
    ENNReal.ofReal (tangentCost CL) = 216 * (36 * L + L^2 + 6 * K * L) := by
  have hc := zero_lt_one.trans_le hCL
  have hk := cost_pos hCL
  rw [tangentCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 216),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (sq_nonneg _),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 36),
    ENNReal.ofReal_mul (show 0 ≤ 6 * cost CL by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),ENNReal.ofReal_pow hc.le]
  simp only [ENNReal.ofReal_ofNat]

include H hsmall

theorem leaf {s : ℝ} (hs : s ∈ times 2) :
    leafLp F g w s 2 (F.vectorPLength g w Z) ≤ ENNReal.ofReal (tangentCost CL) * (Y+δ) := by
  let R := rows F g w Z
  let U := correction g Z
  have hz := H.inverse.regular_Z H.ambient d
  have hr : ContinuousOn R (F.S w) := rows_continuous H hz
  have hu : ContinuousOn U (F.S w) := correction_continuous H hz
  have h₀ : leafLp F g w s 2 (F.vectorPLength g w Z) ≤
      ENNReal.ofReal 216 * leafLp F g w s 2 (R + U) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun y => ?_) _
    have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
    rw [Phase.pullScalar,Real.norm_of_nonneg (show 0 ≤ F.vectorPLength g w Z _ from
      Real.sqrt_nonneg _),Real.norm_eq_abs]
    exact (vector_bound H hz hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hg := correction_leaf H d hs (le_self_add.trans (symbol_bound H hs w))
  have ha := eLpNorm_add_le (VectorTrace.Bulk.pull_measurable (g := g) hr hs)
    (VectorTrace.Bulk.pull_measurable hu hs) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [ENNReal.ofReal_ofNat] at h₀
  refine h₀.trans (mul_le_mul_right (ha.trans (add_le_add (rows_leaf H hsmall d hs) hg)) _
    |>.trans ?_)
  rw [tangentCost_eq H.ambient.constant,mul_assoc (216:ℝ≥0∞),add_mul]
  exact mul_le_mul_right (add_le_add
    (mul_le_mul' le_self_add le_self_add)
    (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (by norm_num) _) _) _)) _

omit hsmall in
theorem mixed :
    MixedEstimate F g w 4 (F.vectorPLength g w Z) (ENNReal.ofReal (tangentCost CL) * (Y+δ)) := by
  have hz := H.inverse.regular_Z H.ambient d
  have hr := MixedEstimate.add H (rows_mixed H d) (correction_mixed H d) (by norm_num)
  have he := MixedEstimate.scale H hr 216
  norm_num only [Nat.cast_ofNat] at he
  refine (MixedEstimate.mono H he (LapseMultipliers.tangent_continuous H hz) ?_).enlarge ?_
  · intro x hx
    rw [abs_of_nonneg (show 0 ≤ F.vectorPLength g w Z x from Real.sqrt_nonneg _)]
    exact vector_bound H hz hx
  rw [tangentCost_eq H.ambient.constant,mul_assoc (216:ℝ≥0∞),add_mul]
  exact mul_le_mul_right (add_le_add_left (mul_le_mul' le_add_self le_self_add) _) _

theorem bulk :
    stripLp F g w 2 (F.vectorPLength g w Z) ≤
      8 * (ENNReal.ofReal (tangentCost CL) * (Y+δ)) := by
  simpa using FirstNormal.bulk_of_uniform H hsmall (by decide : 0 < (2:ℕ))
    (LapseMultipliers.tangent_continuous H (H.inverse.regular_Z H.ambient d))
    (A := ENNReal.ofReal (tangentCost CL) * (Y+δ)) (fun _ hs => by simpa using leaf H hsmall d hs)

end Multiplier
end Curvature.Initial.ForcedStrip.SecondNormal
