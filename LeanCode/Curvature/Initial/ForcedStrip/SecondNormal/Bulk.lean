import Curvature.Initial.ForcedStrip.SecondNormal.Bulk.Endomorphism
import Curvature.Initial.ForcedStrip.SecondNormal.Half
import Curvature.Initial.ForcedStrip.SecondNormal.Derivatives

/-!
# Graph data for the twice-varied normal

Lemma 49.26 (`st:initial-angular:Z-bounds`). Before invoking the graph
estimate, put all terms in K under the same bound. In particular the
nonzero incoming Cartesian vector costs ε times one.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.SecondNormal
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Norms (stripLp mixedLp magnitude)
open VectorTrace (normalForm)
open Bulk (rowsCost rowsCost_finite)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

def dataCost (CL : ℝ) :=
  ENNReal.ofReal (derivativeCost CL) + ENNReal.ofReal (halfCost CL) + (1 + rowsCost CL)

theorem dataCost_finite (CL : ℝ) : dataCost CL < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩,
    ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,rowsCost_finite CL⟩⟩

private theorem scale_rows {δ Y a b r : ℝ≥0∞}
    (hδ : δ ≤ 1) (hm : a + b ≤ r * δ * (1+Y)) :
    δ * (1 + a + b) ≤ (1+r) * (δ * (1+Y)) := by
  rw [add_assoc,mul_add,add_mul,one_mul,mul_one]
  exact add_le_add (le_mul_of_one_le_right zero_le le_self_add)
    ((mul_le_of_le_one_left zero_le hδ).trans (hm.trans_eq (mul_assoc ..)))

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hε : ε ≤ First.threshold CL) (d : Direction w)

local notation "Z" => F.Z w g d
local notation "T" => F.T₂ w g d
local notation "β" => B F g w d
local notation "δ" => ENNReal.ofReal ε
local notation "Y" => F.Z₂ w g d
local notation "A" => F.A₂ w g d
local notation "X" => (A + δ * (1+Y))

include H hε

theorem data_bound :
    VectorTrace.K F g w Z T β (-w.val) ε ≤ dataCost CL * X := by
  have hm := scale_rows (ENNReal.ofReal_le_one.mpr H.ambient.unit) (Bulk.mixed H hε d)
  rw [VectorTrace.K,Multiplier.unit]
  rw [dataCost,add_mul,add_mul]
  exact add_le_add (add_le_add (derivative_bound H hε d) (normal_half H hε d))
    (hm.trans (mul_le_mul_right le_add_self _))

theorem graph_data : VectorTrace.Fields F g w Z T β (-w.val) ε := by
  obtain ⟨_,_,_,ha,_,hz⟩ := H.closure_finite d
  have hx : X < ⊤ := ENNReal.add_lt_top.mpr ⟨ha,ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,hz⟩)⟩
  exact fields H d ((data_bound H hε d).trans_lt (ENNReal.mul_lt_top (dataCost_finite CL) hx))

theorem graph_bound :
    VectorTrace.resultSize F g w Z T (-w.val) ≤
      ENNReal.ofReal (VectorTrace.constant CL) * (dataCost CL * X) :=
  (FirstThresholds.graph H (First.joint hε) (graph_data H hε d)).trans
    (mul_le_mul_right (data_bound H hε d) _)

end Curvature.Initial.ForcedStrip.SecondNormal
