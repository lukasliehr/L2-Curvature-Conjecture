import Curvature.Weighted.SmallFill.Quadratic
import Curvature.Harmonic.Finish.Coefficient.Chain
import Curvature.Harmonic.InteriorHessian.Matrix

/-!
# Smallness of the divergence density of a filled metric

For `st:fd204-1:small-fill` use the existing smooth density map on
the compact symmetric ball of radius 1/4 about the identity. The
first and second derivative bounds there are independent of the fill.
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

theorem difference (G : Field) (r : ℝ) : fill G r - 1 = cut r (G-1) := by
  funext x
  change (1:Mat 3) + χR r x • (G x - 1) - 1 = χR r x • (G x - 1)
  abel

def density (G : Field) (r : ℝ) : Field := densityMatrix ∘ fill G r

include hG

theorem input_smooth : ContDiffOn ℝ ∞ (G-1) (exterior 1) :=
  hG.sub contDiffOn_const

theorem fill_smooth (hr : 2 < r) : ContDiff ℝ ∞ (fill G r) :=
  smooth hr (hG.mono (fun _ hx => lt_trans (by norm_num : (1:ℝ) < 2) hx))

omit hG in
include hpos in
theorem fill_positive (hr : 2 < r) (x : X) : (fill G r x).PosDef :=
  positive hr (fun y hy => hpos y (lt_trans (by norm_num : (1:ℝ) < 2) hy)) x

include hpos in
theorem density_regular (hr : 2 < r) : ContDiff ℝ ∞ (density G r) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (density_smooth (fill_positive hpos hr x)).comp x (fill_smooth hG hr).contDiffAt

include hm

theorem difference_mem (hr : 1 < r) : MemA (fill G r - 1) := by
  rw [difference]
  exact cut_mem (input_smooth hG) hm hr

theorem difference_tendsto :
    Tendsto (fun r => weightedNorm ⊤ 2 (-1/2) (fill G r - 1)) atTop (𝓝 0) := by
  simp_rw [difference]
  exact cut_tendsto (input_smooth hG) hm

theorem eventually_close :
    ∀ᶠ r : ℝ in atTop, ∀ x, ‖fill G r x - 1‖ ≤ 1/4 := by
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (difference_tendsto hG hm)).const_mul Anchored.M
  rw [ENNReal.toReal_zero,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    eventually_gt_atTop (2:ℝ)] with r hr h
  intro x
  exact (Anchored.sup_bound (difference_mem hG hm (by linarith : 1 < r))
    ((fill_smooth hG h).continuous.sub continuous_const) x).trans (le_of_lt hr)

include hpos

theorem density_tendsto :
    Tendsto (fun r => weightedNorm ⊤ 2 (-1/2) (density G r - 1)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := Harmonic.Finish.Coefficient.density_jets
  have hq := difference_tendsto hG hm
  have hq₂ := ENNReal.Tendsto.mul hq (Or.inr ENNReal.zero_ne_top) hq (Or.inr ENNReal.zero_ne_top)
  rw [mul_zero] at hq₂
  have hQ := ENNReal.Tendsto.const_mul hq₂ (Or.inr quadratic_finite)
  rw [mul_zero] at hQ
  have hl : Tendsto (fun r => total ⊤ 2 (fill G r - 1)) atTop (𝓝 0) := by
    simp_rw [difference]
    exact cut_total_tendsto (input_smooth hG) hm
  have hb := ENNReal.Tendsto.const_mul (hl.add hQ) (Or.inr (ENNReal.ofReal_ne_top (r := C)))
  rw [zero_add,mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (2:ℝ),eventually_close hG hm] with r hr hc
  have h₁ := fill_smooth hG hr
  have h₂ := density_regular hG hpos hr
  have hu := difference_mem hG hm (by linarith : 1 < r)
  have he (x : X) := h (h₁.contDiffAt (x := x))
    (Matrix.isHermitian_iff_isSymm.mp (fill_positive hpos hr x).isHermitian) (hc x)
  simp only [← sq]
  apply chain_size (f := fill G r - 1) (u := density G r - 1)
    (h₁.sub contDiff_const) hu (h₂.sub contDiff_const) (zero_le_one.trans hC)
  intro x
  rw [D₁_sub_one (fill G r),D₂_sub_one (fill G r)]
  exact he x

end Curvature.Weighted.FilledMetric
