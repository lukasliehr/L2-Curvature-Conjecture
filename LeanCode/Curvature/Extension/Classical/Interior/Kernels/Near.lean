import Curvature.Extension.Classical.Interior.Kernels.Correction
import Curvature.Extension.Classical.Interior.LocalKernel

/-!
# The local convolution estimate on the fixed shell

The input multiplier `p` is bounded by nine on the common input shell.
Each single-cone operator maps the weighted source to the correction
class. The sum is smooth, so its fixed compact truncation supplies the
extension required in `st:classical-extension:annulus-higher`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

open Weighted
open scoped Radial.RightInverse

namespace Kernels

theorem near_member {u : X → SourceValue} (hu : ContDiff ℝ ∞ u)
    (ht : tsupport u ⊆ (shellG : Set X)) : Radial.SourceMem u :=
  (p_continuous.smul hu.continuous).memLp_of_hasCompactSupport (shell_compact ht).smul_left

theorem near_source_bound {u : X → SourceValue} (hu : ContDiff ℝ ∞ u)
    (ht : tsupport u ⊆ (shellG : Set X)) :
    ‖(near_member hu ht).toY‖ ≤ 9 * lpNorm u 2 volume := by
  have hm : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport (shell_compact ht)
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) lpNorm_nonneg), Radial.SourceMem.norm,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9), ofReal_lpNorm hm]
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards with x
  rw [norm_smul, Real.norm_of_nonneg (p_pos _).le]
  by_cases hx : x ∈ tsupport u
  · have h : ‖x‖ < 8 := (ht hx).2
    exact mul_le_mul_of_nonneg_right (by unfold p; linarith) (norm_nonneg _)
  rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, mul_zero, mul_zero]

theorem cone_represents (a : Radial.Dir) {u : X → SourceValue} (hu : Radial.SourceMem u)
    (hi : ∀ x, Integrable (fun y => pairedKernel a (x-y) (u y))) :
    Represents (Radial.scalarBound.kernelOp a hu.toY)
      (fun x => ∫ y, pairedKernel a (x-y) (u y)) := by
  obtain ⟨hl, hk⟩ := hu.represents
  constructor
  · rw [Radial.ScalarBound.kernelOp_fst]
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr
      (Radial.scalarBound.scalarMatrix_repr a hu.toY.fst i)] with x hx
    apply Subtype.ext
    apply entries.injective
    refine Matrix.ext fun i j => (hx i j).trans ?_
    let L := (entry i j).comp firstL
    change _ = L (∫ y, pairedKernel a (x-y) (u y))
    rw [← L.integral_comp_comm (hi x)]
    apply integral_congr_ae
    filter_upwards [hl] with y hy
    rw [hy]
    rfl
  · rw [Radial.ScalarBound.kernelOp_snd]
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr
      (Radial.scalarBound.vectorMatrix_repr a hu.toY.snd i)] with x hx
    apply Subtype.ext
    apply entries.injective
    refine Matrix.ext fun i j => (hx i j).trans ?_
    let L := (entry i j).comp secondL
    change _ = L (∫ y, pairedKernel a (x-y) (u y))
    rw [← L.integral_comp_comm (hi x)]
    apply integral_congr_ae
    filter_upwards [hk] with y hy
    rw [hy]
    rfl

theorem sum_represents (z : Radial.Dir → Correction) (v : Radial.Dir → X → CorrectionValue)
    (h : ∀ a, Represents (z a) (v a)) :
    Represents (∑ a, z a) (fun x => ∑ a, v a x) := by
  suffices hs : ∀ I : Finset Radial.Dir, Represents (∑ a ∈ I, z a) (∑ a ∈ I, v a) by
    simpa only [← Finset.sum_apply] using! hs Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨Residual.repr_zero _ _ _, Residual.repr_zero _ _ _⟩
  | @insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

def coneCost := ∑ a, ‖Radial.scalarBound.kernelOp a‖ * 9

theorem near_bound (w : Radial.Dir → X → SourceValue) (E : ℝ)
    (hw : ∀ a, ContDiff ℝ ∞ (w a)) (ht : ∀ a, tsupport (w a) ⊆ (shellG : Set X))
    (he : ∀ a, lpNorm (w a) 2 volume ≤ E) :
    ∃ z : Correction, Represents z (shellConvolve w) ∧ ‖z‖ ≤ coneCost * E := by
  let z (a : Radial.Dir) := Radial.scalarBound.kernelOp a (near_member (hw a) (ht a)).toY
  have hi (a) : Integrable (w a) :=
    (hw a).continuous.integrable_of_hasCompactSupport (shell_compact (ht a))
  have hr (a) := cone_represents a (near_member (hw a) (ht a))
    (kernel_local_integrable w hw hi a)
  refine ⟨∑ a, z a, sum_represents z _ hr, ?_⟩
  rw [coneCost, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [mul_assoc]
  exact (Radial.scalarBound.kernelOp a).le_opNorm_of_le
    ((near_source_bound (hw a) (ht a)).trans
      (mul_le_mul_of_nonneg_left (he a) (by norm_num)))

end Kernels
open Kernels

theorem kernel_near :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (w : Radial.Dir → X → SourceValue) (E : ℝ),
      (∀ a, ContDiff ℝ ∞ (w a)) → (∀ a, tsupport (w a) ⊆ (shellG : Set X)) →
      (∀ a, lpNorm (w a) 2 volume ≤ E) →
      Extends (closure (shellD : Set X)) (shellConvolve w) (B * E) := by
  refine ⟨max 1 (cutoffCost * coneCost), le_max_left _ _, fun w E hw ht he => ?_⟩
  obtain ⟨z, hr, hz⟩ := near_bound w E hw ht he
  have hE := (lpNorm_nonneg (f := w (0,false)) (p := 2) (μ := volume)).trans (he (0,false))
  refine (cutoff_extends (kernel_local_smooth w hw ht) hr).mono (Subset.refl _) ?_
  refine (mul_le_mul_of_nonneg_left hz cutoffCost_nonneg).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hE

end Curvature.Extension.Classical.Interior
