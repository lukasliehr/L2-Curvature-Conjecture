import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Rows
import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Correction
import Curvature.Initial.ForcedStrip.FirstNormal.Bulk.Cost
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise

/-!
# The five terms of the graph data norm

Lemma 49.22 (`st:initial-angular:W-bounds`). Assemble the three
derivative estimates, the half-order normal estimate, and the
incoming and lower-order terms. The two analytic estimates on W
enter with their own constants.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open Continuity (frame times dV derivativeLength)
open Phase (coordinate)
open Norms (timeMeasure timeLp leafLp mixedLp magnitude leafH mixedH stripLp stripSup mixedComponents)
open Low (vectorSize kArray)
open VectorTrace (normalForm magnitude_continuous)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}

namespace Bulk
variable (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w)

local notation "W" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "m" => normalForm F g w T
local notation "v₁" => F.v w g d
local notation "p" => F.dP g w (F.a g w)
local notation "β" => B F g w d
local notation "Z" => ENNReal.ofReal (CL*ε)
local notation "δ" => ENNReal.ofReal ε
local notation "M₁" => F.M₁ w g d
local notation "L₁" => F.A₁ w g d
local notation "Y₁" => F.firstThetaSize w g d
local notation "X₁" => mixedH F w 2 2 v₁
local notation "S₁" => (M₁ + L₁ + Y₁)

include H hsmall

theorem derivative_endomorphism {A : ℝ≥0∞}
    (hW : Estimate F g w 4 (F.vectorDLength g w W) A) :
    stripLp F g w 2 (F.tensorPLength g w β) ≤
      2 * (2 * (8 * Z * A) + M₁ * (2 * (29 * Z) + 4 * (8 * Z)^2)) := by
  refine (correction_estimate H hsmall d hW).compare (v := F.tensorPLength g w β)
    (fun _ _ => Real.sqrt_nonneg _) ?_
  intro x hx
  have he := dB_le H d hx (Volume.half H w hsmall x hx)
  rwa [mul_assoc (2:ℝ) (vectorSize g p x)] at he

theorem data_bound {D J : ℝ} (hd : 0 ≤ D) (hj : 0 ≤ J)
    (hW : stripLp F g w 4 (F.vectorDLength g w W) ≤
      ENNReal.ofReal D * S₁)
    (hN : mixedComponents F w 2 (1/2) (coordinate (F.vectorN g w W)) ≤
      ENNReal.ofReal J * (X₁ + δ * S₁)) :
    VectorTrace.K F g w W T β d.e ε ≤
      ENNReal.ofReal (totalCost CL (gradientCost CL) D J) * (X₁ + δ * S₁) := by
  have hc := zero_le_one.trans H.ambient.constant
  have h₁ : Z ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  have hu : Estimate F g w 4 (F.vectorDLength g w W) (ENNReal.ofReal D * S₁) :=
    ⟨LapseMultipliers.full_continuous H (H.inverse.regular_W H.ambient d),hW⟩
  have ha := trace_derivative H hsmall d hu
  have hb := normal_row_derivative H hsmall d hu
  have hf := derivative_endomorphism H hsmall d hu
  have hv := add_le_add (add_le_add (unit_le H d) (normal_row H hsmall d))
    (endomorphism H hsmall d)
  have hh : M₁ ≤ S₁ := le_self_add.trans le_self_add
  rw [ENNReal.ofReal_mul hc] at ha hb hf h₁
  exact (add_le_add (add_le_add (add_le_add (add_le_add ha hb) hf) hN)
    (mul_le_mul_right hv δ)).trans
      (collect hc (zero_le_one.trans (gradientCost_one H.ambient.constant)) hd hj hh h₁)

end Bulk
end Curvature.Initial.ForcedStrip.FirstNormal
