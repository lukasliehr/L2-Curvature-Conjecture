import Curvature.Initial.ForcedStrip.VectorTrace.Pointwise
import Curvature.Initial.ForcedStrip.VectorTrace.Budget
import Curvature.Initial.ForcedStrip.VectorTrace.Transfer

/-!
# The planar estimate at the level of second norms

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
Apply the product measure only after the pointwise calculation.
The error from the difference of the two inverse metrics carries
the same small factor as the ordered planar second partials.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label)
open Continuity (times box)
open Norms (horizontal stripLp)
open Phase (coordinate)
open Fields (timeCostSum)
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

private theorem product_estimate {E : Type*} [NormedAddCommGroup E]
    {f : Label → E} {u v : Label → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : AEStronglyMeasurable u productMeasure) (hv : AEStronglyMeasurable v productMeasure)
    (hh : ∀ z ∈ box 2, ‖f z‖ ≤ a * (u z + b * v z)) :
    eLpNorm f 2 productMeasure ≤ ENNReal.ofReal a *
      (eLpNorm u 2 productMeasure + ENNReal.ofReal b * eLpNorm v 2 productMeasure) := by
  refine le_trans (b := ENNReal.ofReal a * eLpNorm (u + b • v) 2 productMeasure)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _) ?_
  · filter_upwards [ae_restrict_mem (GraphMeasures.measurable_box 2)] with z hz
    exact (hh z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self _) ha)
  · refine mul_le_mul_right ((eLpNorm_add_le hu (hv.const_smul b) (by norm_num)).trans
      (add_le_add le_rfl ?_)) _
    rw [show ENNReal.ofReal b = ‖b‖ₑ by rw [← ofReal_norm,Real.norm_of_nonneg hb]]
    exact eLpNorm_const_smul_le (c := b) (f := v)

def planarCost (CL J₀ : ℝ) := 4096 * (J₀ + CL * 4)
def highCost (CL J₀ : ℝ) := 9 * timeCost CL + 3 * planarCost CL J₀
def totalCost (CL J₀ : ℝ) := 2 * highCost CL J₀ + 3 * timeCost CL
def recoveryCost (CL J₀ : ℝ) := 4 * (32 * (J₀ + 4 * highCost CL J₀))

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient}

namespace Fields

variable (h : Fields F g w V T B c ε) (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2)
  {J₀ : ℝ} (hj : 0 ≤ J₀)
  (hc : ContinuousOn (majorant F g w V T B) (F.S w))
  (he : eLpNorm (majorant F g w V T B ∘ F.X w) 2 productMeasure ≤
    ENNReal.ofReal J₀ * D F g w V T B c ε)

include h H hsmall hj hc he

theorem planar :
    eLpNorm (diagonal F w V c) 2 productMeasure ≤
      ENNReal.ofReal (planarCost CL J₀) * D F g w V T B c ε := by
  have hl := zero_lt_one.trans_le H.ambient.constant
  have hε := H.ambient.positive
  have hm := (Measurable.continuous_pull hc).aestronglyMeasurable (μ := volume)
    (GraphMeasures.measurable_box 2)
  have ho : AEStronglyMeasurable (ordered F w V c) productMeasure := h.ordered_measurable
  refine (product_estimate (by norm_num : (0:ℝ) ≤ 4096) (mul_nonneg hl.le hε.le)
    hm ho (diagonal_le H hsmall h)).trans ?_
  have hd : ENNReal.ofReal (CL * ε) * eLpNorm (ordered F w V c) 2 productMeasure ≤
      ENNReal.ofReal CL * 4 * D F g w V T B c ε := by
    refine (mul_le_mul_right h.ordered_upper _).trans ?_
    rw [ENNReal.ofReal_mul hl.le,mul_mul_mul_comm]
    exact mul_le_mul_right ((mul_le_mul_right (horizontal_le ..) _).trans le_add_self) _
  refine (mul_le_mul_right (add_le_add he hd) _).trans_eq ?_
  rw [planarCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4096),
    ENNReal.ofReal_add hj (by positivity),ENNReal.ofReal_mul hl.le,ENNReal.ofReal_ofNat]
  norm_num
  ring

theorem high_bound :
    horizontal F w 2 2 (coordinate (V - fun _ => c)) ≤
      ENNReal.ofReal (highCost CL J₀) * D F g w V T B c ε := by
  have hl := zero_lt_one.trans_le H.ambient.constant
  have ht := zero_lt_one.trans_le (timeCost_one H.ambient.constant)
  have hp : 0 ≤ planarCost CL J₀ := by unfold planarCost; positivity
  refine h.horizontal_lower.trans ((add_le_add
    (h.zero_le_time.trans (mul_le_mul_right (h.velocity_bound H hsmall) _))
    (mul_le_mul_right (h.planar H hsmall hj hc he) _)).trans_eq ?_)
  rw [highCost,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  ring

theorem total_bound :
    M F w V c ≤ ENNReal.ofReal (totalCost CL J₀) * D F g w V T B c ε := by
  have hl := zero_lt_one.trans_le H.ambient.constant
  have ht := zero_lt_one.trans_le (timeCost_one H.ambient.constant)
  have hp : 0 ≤ highCost CL J₀ := by unfold highCost planarCost; positivity
  refine h.M_le.trans ((add_le_add (mul_le_mul_right (h.high_bound H hsmall hj hc he) _)
    (h.velocity_bound H hsmall)).trans_eq ?_)
  rw [totalCost,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  ring

theorem recover {f : Ambient → ℝ} (hf : ContinuousOn f (F.S w)) (hf₀ : ∀ x, 0 ≤ f x)
    (ha : ∀ z ∈ box 2, f (F.X w z) ≤
      32 * (majorant F g w V T B (F.X w z) + ordered F w V c z)) :
    stripLp F g w 2 f ≤ ENNReal.ofReal (recoveryCost CL J₀) * D F g w V T B c ε := by
  have hl := zero_lt_one.trans_le H.ambient.constant
  have ht := zero_lt_one.trans_le (timeCost_one H.ambient.constant)
  have hp : 0 ≤ highCost CL J₀ := by unfold highCost planarCost; positivity
  have hm := (Measurable.continuous_pull hc).aestronglyMeasurable (μ := volume)
    (GraphMeasures.measurable_box 2)
  have ho : AEStronglyMeasurable (ordered F w V c) productMeasure := h.ordered_measurable
  have hh : ∀ z ∈ box 2, ‖(f ∘ F.X w) z‖ ≤
      32 * ((majorant F g w V T B ∘ F.X w) z + 1 * ordered F w V c z) := by
    intro z hz
    rw [one_mul,Function.comp_apply,Real.norm_of_nonneg (hf₀ _)]
    exact ha z hz
  have hu := product_estimate (by norm_num : (0:ℝ) ≤ 32) zero_le_one hm ho hh
  rw [ENNReal.ofReal_one,one_mul] at hu
  have ha' := h.ordered_upper.trans (mul_le_mul_right (h.high_bound H hsmall hj hc he) 4)
  refine (product_norms H hsmall hf).2.trans ((mul_le_mul_right
    (hu.trans (mul_le_mul_right (add_le_add he ha') _)) _).trans_eq ?_)
  rw [recoveryCost,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 32),ENNReal.ofReal_add hj (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  ring

end Fields
end Curvature.Initial.ForcedStrip.VectorTrace
