import Curvature.Initial.ForcedStrip.VectorTrace.Continuity
import Curvature.Initial.ForcedStrip.VectorTrace.Bulk
import Curvature.Initial.ForcedStrip.VectorTrace.Spatial

/-!
# Integrating the common majorant

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
Use the ambient strip measure on the source terms, then transfer
the common bound to the planar product measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (dV)
open Norms (stripLp magnitude)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

def majorantCost (CL : ℝ) := 4 * (1 + bulkCost CL + 16000000 * bulkCost CL)

theorem majorantCost_pos {CL : ℝ} (hl : 1 ≤ CL) : 0 < majorantCost CL := by
  have hb := zero_lt_one.trans_le (bulkCost_one hl)
  unfold majorantCost
  positivity

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient}

private theorem strip_add {f u : Ambient → ℝ} (hf : ContinuousOn f (F.S w))
    (hu : ContinuousOn u (F.S w)) :
    stripLp F g w 2 (fun x => f x + u x) ≤ stripLp F g w 2 f + stripLp F g w 2 u := by
  have hm := (Volume.closed w F).measurableSet
  exact eLpNorm_add_le (hf.aestronglyMeasurable hm) (hu.aestronglyMeasurable hm) (by norm_num)

namespace Fields

variable (h : Fields F g w V T B c ε) (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
include h H

theorem scalar_continuous : ContinuousOn (Low.vectorSize g (F.dP g w (trace g T))) (F.S w) :=
  LapseMultipliers.size_continuous H (regular_dP H (regular_trace H h.tensor)).smooth.continuousOn

theorem majorant_continuous : ContinuousOn (majorant F g w V T B) (F.S w) :=
  (((h.scalar_continuous H).add (tensorP_continuous H (regular_normalForm H h.tensor))).add
    (theta_continuous H h)).add (continuousOn_const.mul (error_continuous H h))

include hsmall

theorem majorant_estimate :
    eLpNorm (majorant F g w V T B ∘ F.X w) 2 productMeasure ≤
      ENNReal.ofReal (majorantCost CL) * D F g w V T B c ε := by
  have hd := h.scalar_continuous H
  have hm := tensorP_continuous H (regular_normalForm H h.tensor)
  have ht := theta_continuous H h
  have he := error_continuous H h
  have hh : stripLp F g w 2 (fun x => 16000000 * errorSize F g w V T B x) ≤
      ENNReal.ofReal 16000000 * stripLp F g w 2 (errorSize F g w V T B) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => by
      rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 16000000)]) _
  refine (product_norms H hsmall (h.majorant_continuous H)).1.trans (le_trans
    (mul_le_mul_right (strip_add ((hd.add hm).add ht) (continuousOn_const.mul he)) _) ?_)
  refine (mul_le_mul_right (add_le_add
    ((strip_add (hd.add hm) ht).trans (add_le_add ((strip_add hd hm).trans
      (data_le F g w V T B c ε)) (theta_bulk H hsmall h)))
    (hh.trans (mul_le_mul_right (error_bulk H hsmall h) _))) _).trans_eq ?_
  have hb := zero_lt_one.trans_le (bulkCost_one H.ambient.constant)
  rw [majorantCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add zero_le_one hb.le,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 16000000)]
  norm_num
  ring

theorem second_bounds :
    let a := ENNReal.ofReal (recoveryCost CL (majorantCost CL)) * D F g w V T B c ε
    stripLp F g w 2 (F.tensorPLength g w T) ≤ a ∧ stripLp F g w 2 (F.vectorPPLength g w V) ≤ a := by
  have hj := (majorantCost_pos H.ambient.constant).le
  have hc := h.majorant_continuous H
  have he := h.majorant_estimate H hsmall
  exact ⟨h.recover H hsmall hj hc he (tensorP_continuous H h.tensor)
    (fun _ => Real.sqrt_nonneg _) (tensor_approx H hsmall h),
    h.recover H hsmall hj hc he (vectorPP_continuous H h.regular)
    (fun _ => Real.sqrt_nonneg _) (vector_approx H hsmall h)⟩

end Fields
end Curvature.Initial.ForcedStrip.VectorTrace
