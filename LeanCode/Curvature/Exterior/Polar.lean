import Curvature.Analysis.PositivePowers
import Curvature.Measure.Dilation
import Curvature.Measure.RadialTail

/-!
# Euclidean ball volumes and the Newton integral

Lemma 14.2, `st:fm014-1:polar`. The radial integrability criterion
applies to the zero extension from the punctured ball.
-/

open MeasureTheory Metric Set
open scoped ENNReal Real

namespace Curvature.Exterior

open Sobolev (Domain)

theorem ball_volume {d : ℕ} (hd : d = 2 ∨ d = 3) (c : Domain d) {s : ℝ} (hs : 0 < s) :
    0 < volume (ball c s) ∧ volume (ball c s) < ⊤ ∧
    volume.real (ball c s) = (if d = 2 then π else 4 * π / 3) * s ^ d := by
  refine ⟨measure_ball_pos _ _ hs, measure_ball_lt_top, (radial_tail hd c hs).1.trans ?_⟩
  rcases hd with rfl | rfl <;> simp [unitBallVolume_two, unitBallVolume_three]

/-- In three dimensions the Jacobian cancels the singularity and
leaves the integrable radial function `r` on the open interval. -/
theorem newton_integral {s : ℝ} (hs : 0 < s) :
    let A := {z : Domain 3 | 0 < ‖z‖ ∧ ‖z‖ < s}
    IntegrableOn (fun z : Domain 3 => ‖z‖⁻¹) A ∧
    (∫ z in A, ‖z‖⁻¹) = 4 * π * (∫ r in Ioo 0 s, r) ∧
    (∫ z in A, ‖z‖⁻¹) = 2 * π * s ^ 2 := by
  intro A
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioo
  let H := (Ioo 0 s).indicator (fun r : ℝ => r⁻¹)
  have hH : A.indicator (fun z : Domain 3 => ‖z‖⁻¹) = fun z => H ‖z‖ := rfl
  have he : (fun r : ℝ => r ^ (Module.finrank ℝ (Domain 3) - 1) • H r) =
      (Ioo 0 s).indicator (fun r => r) := by
    funext r
    by_cases hr : r ∈ Ioo 0 s
    · unfold H
      rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul, finrank_euclideanSpace_fin,
        show 3 - 1 = (2 : ℕ) from rfl, sq, mul_assoc, mul_inv_cancel₀ hr.1.ne', mul_one]
    · simp [H, hr]
  have hi : IntegrableOn (fun r => r) (Ioo 0 s) ∧ (∫ r in Ioo 0 s, r) = s ^ 2 / 2 := by
    obtain ⟨h, h', -⟩ := PositivePowers.bounded hs (by norm_num : (-1 : ℝ) < 1)
    norm_num at h h'
    exact ⟨h, h'⟩
  have hsub : Ioo 0 s ⊆ Ioi 0 := Ioo_subset_Ioi_self
  have hval : (∫ z in A, ‖z‖⁻¹) = 4 * π * (∫ r in Ioo 0 s, r) := by
    rw [← integral_indicator hA, hH, integral_fun_norm_addHaar volume H, he,
      setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub,
      finrank_euclideanSpace_fin, show volume.real (ball (0 : Domain 3) 1) = 4 * π / 3 from
        unitBallVolume_three, nsmul_eq_mul, smul_eq_mul]
    ring
  refine ⟨?_, hval, by rw [hval, hi.2]; ring⟩
  rw [← integrable_indicator_iff hA, hH, integrable_fun_norm_addHaar volume, he, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
    Measure.restrict_restrict_of_subset hsub]
  exact hi.1

theorem newton_integral_completion {s : ℝ} (hs : 0 < s) :
    let A := {z : Domain 3 | 0 < ‖z‖ ∧ ‖z‖ < s}
    let f := fun z : Domain 3 => ‖z‖⁻¹
    let μ := (volume : Measure (Domain 3)).completion
    IntegrableOn (α := NullMeasurableSpace (Domain 3) volume) f A μ ∧
    (∫ z in A, f z ∂μ) = 2 * π * s ^ 2 := by
  intro A f μ
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioo
  obtain ⟨hi, -, hv⟩ := newton_integral hs
  obtain ⟨hm, he⟩ := integral_restrict_completion hA hi
  exact ⟨hm, he.trans hv⟩

end Curvature.Exterior
