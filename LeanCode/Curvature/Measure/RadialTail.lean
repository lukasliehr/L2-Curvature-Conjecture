import Curvature.Measure.PowerBounds
import Curvature.Measure.BallVolume
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# A radial tail on the complement of an open ball

Part 3, Lemma 11.18 (`st:fm011-1:radial-tail`). The dimension factor
is the actual Euclidean volume of the unit ball multiplied by the
dimension. The formula for balls also covers nonpositive radii.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real

noncomputable section

namespace Curvature

open Sobolev

private theorem radial_tail_aux (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) :
    let H := (Ici a).indicator (fun r : ℝ ↦ r ^ (-(d:ℝ)-1))
    Integrable (fun x : Domain d ↦ H ‖x‖) ∧
    (∫ x : Domain d, H ‖x‖) = d * unitBallVolume d / a := by
  intro H
  have he : (fun r : ℝ ↦ r ^ (Module.finrank ℝ (Domain d) - 1) • H r) =
      (Ici a).indicator (fun r ↦ r ^ (-2 : ℝ)) := by
    funext r
    by_cases hr : r ∈ Ici a
    · have hpos : 0 < r := ha.trans_le hr
      unfold H
      rw [indicator_of_mem hr, indicator_of_mem hr, smul_eq_mul,
        finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_add hpos,
        Nat.cast_sub NeZero.one_le, Nat.cast_one]
      congr 1
      ring
    · simp [H, hr]
  obtain ⟨-, hi, -, hh⟩ := power_tail ha
  have hs : Ici a ⊆ Ioi (0 : ℝ) := Ici_subset_Ioi.mpr ha
  constructor
  · rw [integrable_fun_norm_addHaar volume, he, IntegrableOn,
      integrable_indicator_iff measurableSet_Ici, IntegrableOn,
      Measure.restrict_restrict_of_subset hs]
    exact hi
  · rw [integral_fun_norm_addHaar volume H, he, setIntegral_indicator measurableSet_Ici,
      inter_eq_self_of_subset_right hs, hh, finrank_euclideanSpace_fin, nsmul_eq_mul,
      smul_eq_mul, unitBallVolume]
    ring

theorem radial_tail {d : ℕ} (hd : d = 2 ∨ d = 3) (c : Domain d) {a : ℝ} (ha : 0 < a) :
    let A := {x : Domain d | a ≤ ‖x-c‖}
    let f := fun x : Domain d ↦ ‖x-c‖ ^ (-(d:ℝ)-1)
    volume.real (ball c a) = unitBallVolume d * a ^ d ∧
    IntegrableOn f A ∧ (∫ x in A, f x) = d * unitBallVolume d / a ∧
      (∫ x in A, f x) ≤ 4 * π / a ∧
      (∫⁻ x in A, ENNReal.ofReal (f x)) = ENNReal.ofReal (d * unitBallVolume d / a) := by
  intro A f
  haveI : NeZero d := ⟨by omega⟩
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have he : A.indicator f = fun x ↦
      (Ici a).indicator (fun r ↦ r ^ (-(d:ℝ)-1)) ‖x-c‖ := by
    funext x
    by_cases hx : a ≤ ‖x-c‖ <;> simp [A, f, hx]
  obtain ⟨hi, hv⟩ := radial_tail_aux d ha
  have hm : IntegrableOn f A := by
    rw [← integrable_indicator_iff hA, he]
    exact hi.comp_sub_right c
  have hs : (∫ x in A, f x) = d * unitBallVolume d / a := by
    rw [← integral_indicator hA, he, ← hv]
    exact integral_sub_right_eq_self (fun x : Domain d ↦
      (Ici a).indicator (fun r ↦ r ^ (-(d:ℝ)-1)) ‖x‖) c
  refine ⟨?_, hm, hs, ?_, ?_⟩
  · rw [measureReal_def, (ball_volume_two_three hd c a).1, max_eq_left ha.le,
      ENNReal.toReal_ofReal (mul_nonneg (show 0 ≤ unitBallVolume d from ENNReal.toReal_nonneg) (pow_nonneg ha.le d))]
  · rw [hs]
    apply div_le_div_of_nonneg_right _ ha.le
    rcases hd with rfl | rfl
    · rw [unitBallVolume_two]
      norm_num
      linarith [Real.pi_pos]
    · rw [unitBallVolume_three]
      norm_num
      linarith
  · rw [← ofReal_integral_eq_lintegral_ofReal hm
      (.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _), hs]

end Curvature
