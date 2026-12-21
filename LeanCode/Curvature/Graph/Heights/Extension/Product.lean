import Curvature.Graph.Heights.Extension.Length
import Curvature.Weighted.Multiplier

/-!
# Compact product after a smooth coordinate change

The constants for Step 1 of `st:fd030-3:heights` depend on the
compact overlap and the fixed cutoff, before the function is chosen.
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

open Mixed (binomial subindices mem_subindices derivs smooth_derivs)

variable {T : OpenPartialHomeomorph X X} {K : Set X} {η : X → ℝ}

theorem product_bound (hk : IsCompact K) (hs : K ⊆ T.source)
    (hT : ContDiffOn ℝ ∞ T T.source) (hi : ContDiffOn ℝ 1 T.symm T.target)
    (hη : ContDiffOn ℝ ∞ η T.source) (a : JetIndex 2) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {f : X → ℝ}, LocalSobolev ⊤ 2 f → weakSize ⊤ 4 f univ < ⊤ →
      eLpNorm (derivative (src T) a.val (fun x => η x • (f ∘ T) x)) 4 (volume.restrict K)
        ≤ B * weakSize ⊤ 4 f univ := by
  obtain ⟨C,hC⟩ := Labels.Compact.pull_ae hk hs hT hi
  obtain ⟨A,hA,hp⟩ := compact_pull_bound (E := ℝ) hi hk hs 4
  let c (x : X) := ∑ b ∈ subindices a.val,
    (binomial a.val b : ℝ) * ‖derivs axis (a.val-b) η x‖
  have hc : ContinuousOn c K := by
    refine continuousOn_finsetSum _ fun b _ => continuousOn_const.mul ?_
    exact ((smooth_derivs axis hη T.open_source _).continuousOn.mono hs).norm
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  refine ⟨ENNReal.ofReal (B*C) * (A*13),by finiteness,fun {f} hf hn => ?_⟩
  have ht := localW2_two.mp (((Labels.Compact.restrict_weak hf (tgt T)).comp
    le_rfl hT hi).localW2)
  have he := (ht.product_formula hη (Weighted.mem_indices.mp a.property)).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hs))
  have hh : ∀ᵐ x ∂volume.restrict K,
      ‖derivative (src T) a.val (fun x => η x • (f ∘ T) x) x‖ ≤ (B*C) * ‖(length f ∘ T) x‖ := by
    filter_upwards [ae_restrict_mem hk.measurableSet,he,ae_all_iff.mpr (hC hf)] with x hx hx' hd
    rw [hx',Weighted.productPartial,mul_assoc]
    have hn' : 0 ≤ C * ‖(length f ∘ T) x‖ := (norm_nonneg _).trans (hd a)
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans (hB x hx)) hn'))
    unfold c
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb' : Weighted.degree b ≤ 2 :=
      (Weighted.degree_mono (mem_subindices.mp hb)).trans (Weighted.mem_indices.mp a.property)
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hd ⟨b,Weighted.mem_indices.mpr hb'⟩) (by positivity)
  have hb := (hp ((length_mem hf hn).restrict _)).2
  rw [mul_assoc,mul_assoc]
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 4).trans (mul_le_mul_right
    (hb.trans (mul_le_mul_right ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (length_le hf)) _)) _)

end Curvature.Graph.Heights.Compact
