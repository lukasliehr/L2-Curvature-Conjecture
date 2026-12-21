import Curvature.Weighted.ExteriorCutoff.Estimate
import Curvature.Weighted.Anchored.Product

/-!
# Vanishing of the filled perturbation

In `st:fd204-1:small-fill` use the moving radius itself as the
inner radius for the cutoff estimate. Derivatives at the sphere
vanish by continuity, and no global extension of the input is needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Sobolev (axis classicalGradient Gradient)
open Elliptic (classicalHessian classicalGradient_smooth)
open FilledMetric (χ χR θR)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {r : ℝ} {x : X}

open Extension.Ball.Density (D₁ D₂ H_apply)

variable {Ω : Region} {s : ℕ} {d : ℝ}

theorem size_tail (hc : ContinuousOn f (exterior 1)) (hf : size (exterior 1) d f < ⊤) :
    Tendsto (fun r => size (exterior r) d f) atTop (𝓝 0) := by
  have hm : MemLp (powWeight d f) 2 (vol (exterior 1)) :=
    ⟨((powWeight_smooth d).continuous.continuousOn.smul hc).aestronglyMeasurable
      (exterior 1).isOpen.measurableSet,hf⟩
  have hi := (memLp_indicator_iff_restrict (exterior 1).isOpen.measurableSet).mpr hm
  have ht := Sobolev.tendsto_eLpNorm_tail (by norm_num) (by finiteness) hi
    (fun r => (exterior r : Set X)) (fun r => (exterior r).isOpen.measurableSet)
    (fun _ _ hx => (show _ < _ from hx).le)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (exterior r).isOpen.measurableSet] with x hx
  exact indicator_of_mem (show x ∈ (exterior 1 : Set X) from hr.trans_lt hx) _

variable [CompleteSpace E]

theorem norm_le_total (hf : LocalSobolev Ω s f) :
    weightedNorm Ω s (s - 5/2) f ≤ total Ω s f := by
  apply (ordered_weight_comparison hf ((s:ℝ) - 5/2)).1.trans
  apply le_of_sq_eNorm
  rw [orderedAt,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero,total]
  refine le_trans ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le)
  apply Finset.sum_le_sum
  intro j _
  rw [show (j.val:ℝ) - (s-5/2) - 3/2 = j.val + 1 - s from by ring]
  exact le_rfl

theorem norm_two_le (hf : ContDiff ℝ ∞ f) :
    weightedNorm ⊤ 2 (-1/2) f ≤ total ⊤ 2 f := by
  simpa only [show ((2:ℕ):ℝ)-5/2 = -1/2 by norm_num] using norm_le_total (local_all hf.contDiffOn 2) (Ω := ⊤)

variable (hf : ContDiffOn ℝ ∞ f (exterior 1)) (hm : MemWeighted (exterior 1) 2 (-1/2) f)

include hf hm

theorem total_tail : Tendsto (fun r => total (exterior r) 2 f) atTop (𝓝 0) := by
  have hh : total (exterior 1) 2 f < ⊤ := (finite_iff hm.1).mpr (by rw [show ((2:ℕ):ℝ)-5/2 = -1/2 by norm_num]; exact hm)
  rw [total_two hf,ENNReal.add_lt_top,ENNReal.add_lt_top] at hh
  have hc : ContinuousOn (D₂ f) (exterior 1) := fun _ hy =>
    (Extension.Ball.Density.continuousAt_D₂
      (hf.contDiffAt ((exterior 1).isOpen.mem_nhds hy))).continuousWithinAt
  have h := ((size_tail hf.continuousOn hh.1.1).add
    (size_tail (D₁_smooth hf).continuousOn hh.1.2)).add (size_tail hc hh.2)
  rw [zero_add,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
  exact (total_two (Ω := exterior r) (hf.mono (fun _ hx => hr.trans_lt hx))).symm

theorem cut_mem (hr : 1 < r) : Anchored.MemA (cut r f) := by
  obtain ⟨C,hC,h⟩ := uniform
  have ht := total_bound hr le_rfl hr.le hf (Or.inr rfl : 2 = 1 ∨ 2 = 2)
    hC.le (fun x => (h r hr.le x).2.1) (fun x => (h r hr.le x).2.2.2)
  have hl := local_all (Ω := ⊤) (cut_smooth hr hf).contDiffOn 2
  have hh : total (exterior 1) 2 f < ⊤ := (finite_iff hm.1).mpr (by rw [show ((2:ℕ):ℝ)-5/2 = -1/2 by norm_num]; exact hm)
  have he := (finite_iff hl).mp (ht.trans_lt (ENNReal.mul_lt_top (by finiteness) hh))
  rw [show ((2:ℕ):ℝ)-5/2 = -1/2 by norm_num] at he
  exact he

theorem cut_total_tendsto : Tendsto (fun r => total ⊤ 2 (cut r f)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := uniform
  have hL := ENNReal.Tendsto.const_mul (total_tail hf hm)
    (Or.inr (show (1 + 3 * ENNReal.ofReal C) ≠ ⊤ by finiteness))
  rw [mul_zero] at hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  exact total_bound hr hr.le le_rfl hf (Or.inr rfl) hC.le (fun x => (h r hr.le x).2.1)
    (fun x => (h r hr.le x).2.2.2)

theorem cut_tendsto : Tendsto (fun r => weightedNorm ⊤ 2 (-1/2) (cut r f)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (cut_total_tendsto hf hm)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  exact norm_two_le (cut_smooth hr hf)

end Curvature.Weighted.ExteriorCutoff
