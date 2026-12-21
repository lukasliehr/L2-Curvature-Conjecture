import Curvature.Atoms.WeightedDilation
import Curvature.Extension.Ball.Density.Approximation
import Curvature.Weighted.Products.Basic
import Curvature.Sobolev.ThreeSmooth
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The gradient in the factor-four normalization

In `st:fd039-1:normalized-weights` the three derivatives are stacked
before taking the norm. Each derivative occurs once at unit weight
in the multi-index sum for the metric deviation.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace Curvature.Atoms.NormalizedWeights

open Weighted (X JetIndex degree)
open Mixed (unitIndex)
open Sobolev (classicalGradient axis)
open Extension.Classical (classicalPartial)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gradient_bound {h : X → E} (hh : ContDiff ℝ ∞ h) (e : E) :
    eLpNorm (classicalGradient h) 2 volume ≤ weightedSum 2 (-1/2) (fun x => h x - e) := by
  let ι : Fin 3 ↪ JetIndex 2 := by
    refine ⟨fun i => ⟨unitIndex i,Weighted.mem_indices.mpr (by simp)⟩,?_⟩
    intro i j hij
    have H : unitIndex i i = unitIndex j i := congrArg (fun a : JetIndex 2 => a.val i) hij
    by_contra hn
    simp [unitIndex,hn] at H
  have hm (i : Fin 3) : AEStronglyMeasurable (fun x => classicalGradient h x i) volume :=
    ((hh.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i))).aestronglyMeasurable
  refine (Extension.Ball.Density.eLpNorm_gradient_le_sum (by norm_num : (1:ℝ≥0∞) ≤ 2) hm).trans ?_
  unfold weightedSum
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map ι)))
  rw [Finset.sum_map]
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ι,Function.Embedding.coeFn_mk,Weighted.degree_unit,Nat.cast_one,
    show -(-1/2 : ℝ)-3/2+1 = 0 by norm_num,Real.rpow_zero,one_smul,
    classicalPartial,Weighted.coordinateDirections_unit,Sobolev.directional,fderiv_sub_const]
  rfl

theorem gradient_scale (h : X → E) :
    eLpNorm (classicalGradient (fun x => h ((4:ℝ) • x))) 2 volume =
      ENNReal.ofReal ((4:ℝ) ^ (-1/2 : ℝ)) * eLpNorm (classicalGradient h) 2 volume := by
  have he : classicalGradient (fun x => h ((4:ℝ) • x)) =
      (4:ℝ) • (fun x => classicalGradient h ((4:ℝ) • x)) := by
    funext x
    apply PiLp.ext
    intro i
    change fderiv ℝ (fun y => h ((4:ℝ) • y)) x (axis i) = (4:ℝ) • fderiv ℝ h _ _
    rw [fderiv_comp_smul (f := h),smul_apply]
  have hb := weighted_dilation (by norm_num : (0:ℝ) < 4) (fun _ => 1) (classicalGradient h)
  simp only [one_smul] at hb
  rw [he,eLpNorm_const_smul,hb,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    show (4:ℝ) * 4 ^ (-3/2:ℝ) = 4 ^ (-1/2:ℝ) by
      rw [show (-1/2:ℝ) = 1 + (-3/2:ℝ) by norm_num,Real.rpow_add (by norm_num : (0:ℝ) < 4),
        Real.rpow_one]]

end Curvature.Atoms.NormalizedWeights
