import Curvature.Measure.PolarIntegral
import Curvature.Measure.Dilation

/-!
# Reflection of the exterior collar into the unit ball

Part 5, Theorem 24.7 (`sc:extension:all-orders`). Nonnegative integrals
include arbitrary infinite values. The one-dimensional substitution acts
on the entire radial line after extension by zero.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Curvature.Extension.Ball

open Curvature.Angular

theorem unit_sphere_null : volume (Metric.sphere (0 : Space) 1) = 0 :=
  Measure.addHaar_sphere _ _ _

private theorem radial_substitution {B : ℝ} (hB : 0 < B) (F : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ, ENNReal.ofReal 4 * F (1 - B * (r-1))) =
      ENNReal.ofReal (4 / B) * ∫⁻ s, F s := by
  let e := dilationEquiv (-B) hB
  have he := (dilation_preserving volume (-B) hB).lintegral_comp_emb
    e.measurableEmbedding (fun t ↦ F (1-t))
  rw [lintegral_smul_measure, lintegral_sub_left_eq_self F] at he
  have hs : (fun r : ℝ ↦ F (1 - B * (r-1))) = (fun r ↦ F (1 - e r)) := by
    funext r
    change F _ = F (1 - (-B + B * r))
    ring_nf
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hs, he,
    Module.finrank_self, pow_one, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num), div_eq_mul_inv]

private theorem radial_bounds {δ B r : ℝ} (hd : 0 < δ) (hd' : δ < 1 / 4) (hB : 1 ≤ B)
    (hr : 1 < r ∧ r < 1 + δ / B) :
    0 < 1 - B * (r-1) ∧ 1 - B * (r-1) < 1 ∧
      ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal 4 * ENNReal.ofReal ((1 - B * (r-1)) ^ 2) := by
  have hb : 0 < B := zero_lt_one.trans_le hB
  have ht : B * (r-1) < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hb).mp (by linarith [hr.2])
  have hu : 0 < B * (r-1) := mul_pos hb (by linarith [hr.1])
  have hv : δ / B ≤ δ := div_le_self hd.le hB
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have h : r ≤ 2 * (1 - B * (r-1)) := by linarith [hr.2]
  nlinarith [sq_le_sq' (by linarith [hr.1] : -(2 * (1 - B * (r-1))) ≤ r) h]

/-- Reflection in each ray takes the active exterior region to the
interior annulus. Its volume loss is at most four divided by the scale. -/
theorem collar_lintegral_le {δ B : ℝ} (hd : 0 < δ) (hd' : δ < 1 / 4)
    (hB : 1 ≤ B) {J : Space → ℝ≥0∞} (hJ : Measurable J) :
    (∫⁻ x in {x : Space | 1 < ‖x‖ ∧ ‖x‖ < 1 + δ / B},
      J ((1 - B * (‖x‖ - 1)) • (‖x‖⁻¹ • x))) ≤
      ENNReal.ofReal (4 / B) * ∫⁻ y in ball (0 : Space) 1, J y := by
  let A := {x : Space | 1 < ‖x‖ ∧ ‖x‖ < 1 + δ / B}
  let U := ball (0 : Space) 1
  let G := fun x : Space ↦ J ((1 - B * (‖x‖ - 1)) • (‖x‖⁻¹ • x))
  let F := (Ioi (0 : ℝ)).indicator (fun s : ℝ ↦ ENNReal.ofReal (s ^ 2) *
    ∫⁻ w : Sphere, U.indicator J (s • (w : Space)) ∂σ)
  have hA : MeasurableSet A := (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hG : Measurable G := hJ.comp (by fun_prop)
  have he : (∫⁻ s, F s) = ∫⁻ y in U, J y := by
    rw [← lintegral_indicator (show MeasurableSet U from measurableSet_ball),
      lintegral_polar_three (hJ.indicator measurableSet_ball)]
    exact lintegral_indicator measurableSet_Ioi _
  change (∫⁻ x in A, G x) ≤ ENNReal.ofReal (4/B) * ∫⁻ y in U, J y
  rw [← he, ← radial_substitution (zero_lt_one.trans_le hB),
    ← lintegral_indicator hA, lintegral_polar_three (hG.indicator hA)]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := Ioi (0 : ℝ))) le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  have hn (w : Sphere) : ‖r • (w : Space)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere w, Real.norm_of_nonneg hr'.le, mul_one]
  by_cases ha : 1 < r ∧ r < 1 + δ / B
  · obtain ⟨hs, hs', hbound⟩ := radial_bounds hd hd' hB ha
    let s := 1 - B * (r-1)
    have hcomp (w : Sphere) :
        A.indicator G (r • (w : Space)) = U.indicator J (s • (w : Space)) := by
      have hw : r • (w : Space) ∈ A := by simpa only [A, mem_setOf, hn] using ha
      have hu : s • (w : Space) ∈ U := by
        simpa [U, norm_smul, norm_eq_of_mem_sphere w, Real.norm_of_nonneg hs.le, s] using hs'
      rw [indicator_of_mem hw, indicator_of_mem hu]
      dsimp only [G, s]
      rw [hn, inv_smul_smul₀ hr'.ne']
    change _ ≤ ENNReal.ofReal 4 * (Ioi (0 : ℝ)).indicator _ s
    rw [indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
    simp_rw [hcomp]
    rw [← mul_assoc]
    exact mul_le_mul_left hbound _
  · have hzero (w : Sphere) : A.indicator G (r • (w : Space)) = 0 := by
      exact indicator_of_notMem (by simpa only [A, mem_setOf, hn] using ha) _
    simp only [hzero, lintegral_zero, mul_zero, zero_le]

end Curvature.Extension.Ball
