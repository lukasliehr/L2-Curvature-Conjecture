import Curvature.Initial.FirstOrder.Chart
import Curvature.Sharp.ScalarStrip

/-!
# Controlling the bulk norm by the incoming trace

The line argument for `st:fd067-1:graph-first-order` works entirely
with extended norms. Only the derivative and incoming trace need
be known square integrable for the conclusion to be finite.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Label Plane)
open Continuity (times box)
open Sharp.ScalarStrip (Data direction time_increment)

variable {b : ℝ} {w Z : Label → ℝ}

private theorem length (hb : b ≤ 2) : volume (times b) ≤ 4 := by
  rw [times,Real.volume_Icc]
  exact (ENNReal.ofReal_le_ofReal (show b - (-2) ≤ 4 by linarith)).trans_eq (by norm_num)

private theorem time_one {Z : ℝ → ℝ} (hb : b ≤ 2) (hc : ContinuousOn Z (times b)) :
    eLpNorm Z 1 (volume.restrict (times b)) ≤ 2 * eLpNorm Z 2 (volume.restrict (times b)) := by
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (hc.aestronglyMeasurable (μ := volume) measurableSet_Icc)
  rw [Measure.restrict_apply_univ,ENNReal.toReal_one,ENNReal.toReal_ofNat,
    show (1/1-1/2:ℝ) = 1/2 by norm_num] at hh
  rw [mul_comm]
  refine hh.trans (mul_le_mul_right ?_ _)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [← ENNReal.rpow_mul_natCast,show (1/2:ℝ) * ((2:ℕ):ℝ) = 1 by norm_num,
    ENNReal.rpow_one]
  exact (length hb).trans_eq (by norm_num)

private theorem square_line {x y z : ℝ≥0∞} (h : x ≤ y + 2*z) :
    x^2 ≤ 9 * (y^2 + z^2) := by
  rcases le_total y z with hz|hz
  · have hh : x ≤ 3*z := h.trans ((add_le_add hz le_rfl).trans_eq (by ring))
    exact (ENNReal.pow_le_pow_left hh).trans (by
      rw [mul_pow,show (3:ℝ≥0∞)^2 = 9 by norm_num]
      exact mul_le_mul_right le_add_self _)
  · have hh : x ≤ 3*y :=
      h.trans ((add_le_add le_rfl (mul_le_mul_right hz _)).trans_eq (by ring))
    exact (ENNReal.pow_le_pow_left hh).trans (by
      rw [mul_pow,show (3:ℝ≥0∞)^2 = 9 by norm_num]
      exact mul_le_mul_right le_self_add _)

theorem norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} (v : X → ℝ) :
    eLpNorm v 2 μ ^ 2 = ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := 2) two_ne_zero

theorem line (H : Data (box b) direction w Z) (hb : b ≤ 2) (y : Plane)
    {t : ℝ} (ht : t ∈ times b) :
    ‖w (t,y)‖ₑ^2 ≤ 9 * (‖w (-2,y)‖ₑ^2 + ∫⁻ r in times b, ‖Z (r,y)‖ₑ^2) := by
  have hc : ContinuousOn (fun r => Z (r,y)) (times b) :=
    H.control.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx,trivial⟩)
  have he := time_increment H y le_rfl ht.1 ht.2
  have hh : ‖w (t,y) - w (-2,y)‖ₑ ≤ 2 * eLpNorm (fun r => Z (r,y)) 2
      (volume.restrict (times b)) := by
    refine le_trans ?_ (time_one hb hc)
    rw [eLpNorm_one_eq_lintegral_enorm,Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (he.trans (le_abs_self _))).trans ?_
    rw [← Real.enorm_eq_ofReal_abs]
    exact (enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono' (Measure.restrict_mono_set _ (Icc_subset_Icc_right ht.2)) (fun _ => le_rfl))
  rw [← norm_sq (μ := volume.restrict (times b)) (fun r => Z (r,y))]
  refine square_line ?_
  calc
    _ = ‖w (-2,y) + (w (t,y) - w (-2,y))‖ₑ := by rw [add_sub_cancel]
    _ ≤ _ := (enorm_add_le ..).trans (add_le_add le_rfl hh)

theorem bulk_line (H : Data (box b) direction w Z) (ha : -2 ≤ b) (hb : b ≤ 2) :
    eLpNorm w 2 (product b) ≤ 6 * (eLpNorm (fun y => w (-2,y)) 2 volume +
      eLpNorm Z 2 (product b)) := by
  have he (v : Label → ℝ) (hv : ContinuousOn v (box b)) :
      eLpNorm v 2 (product b) ^ 2 = ∫⁻ y, ∫⁻ r in times b, ‖v (r,y)‖ₑ^2 := by
    have hm : AEMeasurable (fun x => ‖v x‖ₑ^2) (product b) :=
      (hv.aemeasurable (GraphMeasures.measurable_box b)).enorm.pow_const 2
    rw [norm_sq,product_eq]
    rw [product_eq] at hm
    exact lintegral_prod_symm _ hm
  have h₀ : Continuous (fun y => w (-2,y)) :=
    Parabolic.Graph.slice_continuous H.continuous (left_mem_Icc.mpr ha)
  have hi (y : Plane) :
      (∫⁻ t in times b, ‖w (t,y)‖ₑ^2) ≤
        36 * (‖w (-2,y)‖ₑ^2 + ∫⁻ r in times b, ‖Z (r,y)‖ₑ^2) := by
    refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun _ ht =>
      line H hb y ht)).trans ?_
    rw [setLIntegral_const]
    exact (mul_le_mul_right (length hb) _).trans_eq (by ring)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [he w H.continuous,mul_pow,show (6:ℝ≥0∞)^2 = 36 by norm_num]
  refine (lintegral_mono hi).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (h₀.measurable.enorm.pow_const 2),
    ← he Z H.control,← norm_sq (μ := volume) (fun y => w (-2,y))]
  refine mul_le_mul_right ?_ _
  rw [add_sq]
  exact add_le_add (le_self_add) le_rfl

end Curvature.Initial.FirstOrder
