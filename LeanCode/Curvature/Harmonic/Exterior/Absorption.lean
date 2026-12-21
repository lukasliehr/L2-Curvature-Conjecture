import Curvature.Harmonic.Exterior.Absorption.Estimate

/-!
# Scalar Hessian estimate on a harmonic end

In step 3 of `st:a3-harmonic-order:coordinates`, the sum of all
ordered second partials is estimated before selecting one entry.
Only the coefficient bound and the norm of the cutoff times the
pointwise error majorant are needed.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open RicciCoordinates (Mat part)
open Sobolev Extension.Ball.Density
open Weighted (exterior vol)

variable {r N B D : ℝ} {θ W F : X → ℝ} {a : X → Mat 3}

theorem Cutoff.absorption (h : Cutoff r θ) (hw : ContDiffOn ℝ ∞ W (exterior (r+1)))
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw₂ : eLpNorm W 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B)
    (hw₁ : ∀ i, eLpNorm (part i W) 2 (vol (exterior (r+1))) ≤ ENNReal.ofReal B)
    (ha : ∀ x ∈ (exterior (r+1) : Set X), ‖a x - 1‖ ≤ 1/2)
    (he : ∀ x ∈ (exterior (r+1) : Set X),
      |∑ i, ∑ j, a x i j * part i (part j W) x| ≤ F x)
    (hF : eLpNorm (θ * F) 2 volume ≤ ENNReal.ofReal D) (i j : Fin 3) :
    eLpNorm (θ * part i (part j W)) 2 volume ≤ ENNReal.ofReal (absorptionConstant * B + 2 * D) := by
  let T := D₂ (θ * W)
  let R := Cutoff.remainder θ W
  have ht : MemLp T 2 volume :=
    (D₂_continuous (h.product_smooth hw)).memLp_of_hasCompactSupport (D₂_compact h.compact.mul_right)
  obtain ⟨hr,hr'⟩ := h.remainder_bound hw hB hw₂ hw₁
  have hC := zero_le_one.trans cutoffConstant_ge
  have hm : eLpNorm (θ * part i (part j W)) 2 volume ≤ eLpNorm (T - R) 2 volume := by
    refine eLpNorm_mono fun x => ?_
    have heq : (T - R) x = θ x • D₂ W x := sub_sub_cancel _ _
    have hi : (θ * part i (part j W)) x = (T - R) x i j := by
      rw [heq,Pi.mul_apply]
      by_cases hx : x ∈ (exterior (r+1) : Set X)
      · have hh : part i (part j W) x = D₂ W x i j :=
          H_apply (hw.contDiffAt ((exterior _).isOpen.mem_nhds hx)) (axis i) (axis j)
        rw [hh]
        rfl
      · simp [(h.outside (W := W) hx).1]
    rw [hi]
    exact (PiLp.norm_apply_le _ _).trans (PiLp.norm_apply_le _ _)
  refine hm.trans ((eLpNorm_sub_le ht.1 hr.1 (by norm_num : 1 ≤ (2:ℝ≥0∞))).trans
    ((add_le_add (h.estimate hw hB hD hw₂ hw₁ ha he hF) hr').trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs := S₃_pos
  unfold absorptionConstant
  nlinarith [mul_nonneg (mul_nonneg hs.le hC) hB]

end Curvature.Harmonic.ExteriorChart
