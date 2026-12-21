import Curvature.Graph.Heights.Extension.Compact

/-!
# Comparing the ordered and multi-index norms

This comparison is used before and after the change of patch
in the compact extension estimate for `st:fd030-3:heights`.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Compact
open Weighted (LocalSobolev derivative JetIndex Region vol)
open Sobolev (axis)
open Mixed (unitIndex)
open Labels.Compact (length)
open Extension.Ball.Density (eLpNorm_gradient_le_sum)

set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false


theorem length_le {f : X → ℝ} (hf : LocalSobolev ⊤ 2 f) :
    eLpNorm (length f) 4 volume ≤ 13 * weakSize ⊤ 4 f univ := by
  let N := weakSize ⊤ 4 f univ
  have hh (a : JetIndex 2) : eLpNorm (derivative ⊤ a.val f) 4 volume ≤ N := by
    unfold N weakSize
    rw [Measure.restrict_univ]
    exact Finset.single_le_sum (f := fun b : JetIndex 2 =>
      eLpNorm (derivative ⊤ b.val f) 4 volume) (fun _ _ => zero_le) (Finset.mem_univ _)
  have he : eLpNorm f 4 volume ≤ N := by
    simpa only [Weighted.zeroIndex_val,Weighted.derivative_zero] using hh (Weighted.zeroIndex 2)
  have hg : eLpNorm (Weighted.gradient ⊤ f) 4 volume ≤ 3 * N := by
    have hm (i : Fin 3) := (hf.partial_local (α := unitIndex i) (by simp)).aestronglyMeasurable
    simp only [Weighted.vol_top] at hm
    refine (eLpNorm_gradient_le_sum (by norm_num : (1:ℝ≥0∞) ≤ 4) hm).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      hh ⟨unitIndex j,Weighted.mem_indices.mpr (by simp)⟩)).trans_eq (by simp [nsmul_eq_mul])
  have hd : eLpNorm (Weighted.hessian ⊤ f) 4 volume ≤ 9 * N := by
    simpa only [Weighted.vol_top,Opens.coe_top,N] using Labels.Compact.hessian_four hf
  have hm := hf.localL2.aestronglyMeasurable
  have hm₁ := (hf.of_le (by decide : 1 ≤ 2)).gradient_local.aestronglyMeasurable
  have hm₂ := hf.hessian_local.aestronglyMeasurable
  rw [Weighted.vol_top] at hm hm₁ hm₂
  have h := (eLpNorm_add_le (hm.norm.add hm₁.norm) hm₂.norm
    (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans
      (add_le_add (eLpNorm_add_le hm.norm hm₁.norm (by norm_num)) le_rfl)
  rw [eLpNorm_norm,eLpNorm_norm,eLpNorm_norm] at h
  refine h.trans ((add_le_add (add_le_add he hg) hd).trans_eq ?_)
  unfold N
  ring

theorem length_mem {f : X → ℝ} (hf : LocalSobolev ⊤ 2 f) (hn : weakSize ⊤ 4 f univ < ⊤) :
    MemLp (length f) 4 volume := by
  have hm := hf.localL2.aestronglyMeasurable
  have hm₁ := (hf.of_le (by decide : 1 ≤ 2)).gradient_local.aestronglyMeasurable
  have hm₂ := hf.hessian_local.aestronglyMeasurable
  rw [Weighted.vol_top] at hm hm₁ hm₂
  exact ⟨(hm.norm.add hm₁.norm).add hm₂.norm,
    (length_le hf).trans_lt (ENNReal.mul_lt_top (by norm_num) hn)⟩

end Curvature.Graph.Heights.Compact
