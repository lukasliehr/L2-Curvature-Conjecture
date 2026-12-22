import Curvature.Initial.RadialCutoff
import Curvature.Measure.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# A radial cutoff and its dilations

Lemma 75.4 (`st:xb-109:dilated-cutoff`). Use the same profile at every
radius. The covector norm is the operator norm for Euclidean space and
the upper bound uses the actual supremum over all points.
-/

open MeasureTheory Set
open scoped ContDiff

namespace Curvature.Optical

/-- The derivative norm used below is exactly the Euclidean covector length. -/
theorem fderiv_euclidean_norm {d : ℕ} (χ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ χ x‖ = Real.sqrt (∑ i, (fderiv ℝ χ x (EuclideanSpace.single i 1)) ^ 2) := by
  have h := (EuclideanSpace.basisFun (Fin d) ℝ).norm_dual (fderiv ℝ χ x)
  simpa only [Real.sqrt_sq (norm_nonneg _), EuclideanSpace.basisFun_apply] using
    congrArg Real.sqrt h

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem fderiv_dilate {χ : V → ℝ} (hχ : Differentiable ℝ χ) (R : ℝ) (x : V) :
    fderiv ℝ (fun y => χ (R⁻¹ • y)) x = R⁻¹ • fderiv ℝ χ (R⁻¹ • x) := by
  have hd := (hχ (R⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹)
  refine hd.fderiv.trans ?_
  ext v
  simp

theorem fderiv_dilate_le {χ : V → ℝ} (hχ : Differentiable ℝ χ)
    (hb : BddAbove (range fun x => ‖fderiv ℝ χ x‖)) {R : ℝ} (hR : 0 < R) (x : V) :
    ‖fderiv ℝ (fun y => χ (R⁻¹ • y)) x‖ ≤ R⁻¹ * ⨆ y, ‖fderiv ℝ χ y‖ := by
  rw [fderiv_dilate hχ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  exact mul_le_mul_of_nonneg_left (le_ciSup hb _) (inv_nonneg.mpr hR.le)

theorem sup_fderiv_dilate {χ : V → ℝ} (hχ : Differentiable ℝ χ)
    (hb : BddAbove (range fun x => ‖fderiv ℝ χ x‖)) {R : ℝ} (hR : 0 < R) :
    (⨆ x, ‖fderiv ℝ (fun y => χ (R⁻¹ • y)) x‖) ≤ R⁻¹ * ⨆ x, ‖fderiv ℝ χ x‖ :=
  ciSup_le (fderiv_dilate_le hχ hb hR)

theorem dilated_cutoff (d : ℕ) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x y, ‖x‖ = ‖y‖ → χ x = χ y) ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1 ∧ (‖x‖ ≤ 1 → χ x = 1) ∧ (2 ≤ ‖x‖ → χ x = 0)) ∧
      MemLp χ 2 volume ∧
      MemLp (α := NullMeasurableSpace _ volume) χ 2 volume.completion ∧
      BddAbove (range fun x => ‖fderiv ℝ χ x‖) ∧
      ∀ R : ℝ, 0 < R →
        (∀ x, fderiv ℝ (fun y => χ (R⁻¹ • y)) x = R⁻¹ • fderiv ℝ χ (R⁻¹ • x)) ∧
        (⨆ x, ‖fderiv ℝ (fun y => χ (R⁻¹ • y)) x‖) ≤ R⁻¹ * ⨆ x, ‖fderiv ℝ χ x‖ := by
  let χ := Initial.radialCutoff 1 2 (V := EuclideanSpace ℝ (Fin d))
  obtain ⟨hc, hk, _, hr, hx⟩ := Initial.radial_cutoff (V := EuclideanSpace ℝ (Fin d))
    zero_lt_one (by norm_num : (1:ℝ) < 2)
  have hm : MemLp χ 2 volume := hc.continuous.memLp_of_hasCompactSupport hk
  have hb : BddAbove (range fun x => ‖fderiv ℝ χ x‖) := by
    obtain ⟨B,hB⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv (by simp))
    exact ⟨B, forall_mem_range.mpr hB⟩
  have hd : Differentiable ℝ χ := hc.differentiable (by simp)
  exact ⟨χ,hc,hk,hr,hx,hm,hm.comp_measurePreserving (measurePreserving_from_completion volume),hb,
    fun R hR => ⟨fderiv_dilate hd R, sup_fderiv_dilate hd hb hR⟩⟩

end Curvature.Optical
