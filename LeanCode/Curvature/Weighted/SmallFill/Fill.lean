import Curvature.Weighted.SmallFill.Density

/-!
# Large radii give small filled coefficients

For `st:fd204-1:small-fill` choose a single integer radius after
the metric and tolerance have been fixed. The same choice gives the
quadratic-form bounds and the weighted norm estimate.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.FilledMetric

open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)
open Harmonic.Finish (densityMatrix density_smooth close_bounds D₁_sub_one D₂_sub_one)
open ExteriorCutoff (cut cut_smooth cut_mem cut_tendsto cut_total_tendsto chain_size
  quadraticConstant quadratic_finite total)
open Anchored (MemA)

local instance : InnerProductSpace ℝ (Mat 3) := Harmonic.InteriorHessian.frobeniusInner 3

variable {G : Field} {r : ℝ} (hG : ContDiffOn ℝ ∞ G (exterior 1))
    (hpos : ∀ x ∈ exterior 1, (G x).PosDef) (hm : MemWeighted (exterior 1) 2 (-1/2) (G-1))

include hG hpos hm

theorem small_fill {τ : ℝ} (hτ : 0 < τ) :
    ∃ L : ℕ, 4 ≤ L ∧ ContDiff ℝ ∞ (fill G L) ∧ ContDiff ℝ ∞ (density G L) ∧
      (∀ x, (fill G L x).PosDef) ∧
      (∀ x, density G L x = Real.sqrt (fill G L x).det • (fill G L x)⁻¹) ∧
      (∀ x (v : X), 1 / 2 * ‖v‖^2 ≤ v.ofLp ⬝ᵥ fill G L x *ᵥ v.ofLp ∧
        v.ofLp ⬝ᵥ fill G L x *ᵥ v.ofLp ≤ 3 / 2 * ‖v‖^2) ∧
      MemA (fill G L - 1) ∧ MemA (density G L - 1) ∧
      weightedNorm ⊤ 2 (-1/2) (density G L - 1) ≤ ENNReal.ofReal τ := by
  have ht := density_tendsto hG hpos hm
  have hu := ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hτ))
  have hs : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨L,hL,hc,hb⟩ :=
    ((eventually_ge_atTop (4:ℕ)).and (hs.eventually ((eventually_close hG hm).and hu))).exists
  have hr : 2 < (L:ℝ) := lt_of_lt_of_le (by norm_num : (2:ℝ) < 4) (by exact_mod_cast hL)
  have hp := density_regular hG hpos hr
  have hq : weightedNorm ⊤ 2 (-1/2) (density G L - 1) < ENNReal.ofReal τ := hb
  refine ⟨L,hL,fill_smooth hG hr,hp,fill_positive hpos hr,fun _ => rfl,?_,
    difference_mem hG hm (by linarith : 1 < (L:ℝ)),⟨?_,hq.trans ENNReal.ofReal_lt_top⟩,hq.le⟩
  · intro x v
    have hh := close_bounds ((hc x).trans (by norm_num : (1:ℝ)/4 ≤ 1/2)) v
    norm_num at hh ⊢
    exact hh
  · exact ExteriorCutoff.local_all (hp.sub contDiff_const).contDiffOn 2

end Curvature.Weighted.FilledMetric
