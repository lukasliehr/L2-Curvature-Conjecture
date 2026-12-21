import Curvature.Analysis.Lorentz.Rearrangement
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Distribution formulas for Lorentz quantities

Parts (ii), (iii), (v) of Lemma 11.22 (`st:cz-a:rearrangement`) and
part (4) of Lemma 31.17 (`st:strichartz-abs-a:lorentz-dyadic`). All formulas
use nonnegative extended values, including infinite superlevel measures.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Curvature.Lorentz

variable {X : Type*} [MeasurableSpace X] {p : ℝ}

/-- The weighted layer-cake identity also holds for infinite heights. -/
theorem weighted_layer_cake (μ : Measure X) [SFinite μ] {w u : X → ℝ≥0∞}
    (hw : Measurable w) (hu : Measurable u) :
    (∫⁻ x, w x * u x ∂μ) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ x in {x | ENNReal.ofReal a < u x}, w x ∂μ := by
  let F : X → ℝ → ℝ≥0∞ := fun x a => if ENNReal.ofReal a < u x then w x else 0
  have hm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd.ennreal_ofReal (hu.comp measurable_fst))
      (hw.comp measurable_fst) measurable_const
  have hf (x : X) : (∫⁻ a in Ioi (0 : ℝ), F x a) = w x * u x := by
    have h : F x = {a : ℝ | ENNReal.ofReal a < u x}.indicator (fun _ => w x) := by
      ext1 a
      simp only [F, indicator, mem_setOf_eq]
    rw [h, setLIntegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      setLIntegral_const, inter_comm]
    exact congrArg (w x * ·) (volume_interval (u x))
  simp_rw [← hf]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro a
  rw [← lintegral_indicator (measurableSet_lt measurable_const hu)]
  apply lintegral_congr
  intro x
  by_cases h : ENNReal.ofReal a < u x <;> simp [F, indicator, h]

section Quantities
variable {E : Type*} [NNNorm E] (μ : Measure X) (f : X → E)

/-- On interchanging the rays the inner integral is a power integral on
the strict superlevel interval, including both extreme endpoints. -/
theorem one_eq_distribution (hp : 0 < p) :
    one μ f p = ENNReal.ofReal p *
      ∫⁻ a in Ioi (0 : ℝ), distribution μ f a ^ (1 / p) := by
  have hv : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (1 / p - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [one, weighted_layer_cake _ hv (measurable_rearrangement μ f),
    ← lintegral_const_mul _ ((antitone_distribution μ f).measurable.pow_const _)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  rw [Measure.restrict_restrict (measurableSet_lt measurable_const (measurable_rearrangement μ f)),
    inter_comm]
  change (∫⁻ t in {t : ℝ | 0 < t ∧ ENNReal.ofReal a < rearrangement μ f t},
    ENNReal.ofReal (t ^ (1 / p - 1))) = _
  rw [superlevel_set μ f (mem_Ioi.mp ha).le, power_integral (one_div_pos.mpr hp),
    one_div, ENNReal.ofReal_inv_of_pos hp, div_eq_mul_inv, inv_inv, mul_comm]

/-- Comparison from below at positive rational levels. The right factor
can be zero or infinite. -/
theorem rpow_mul_le_of_rat {x y z : ℝ≥0∞} (hp : 0 < p)
    (h : ∀ a : ℚ, 0 < (a : ℝ) → ENNReal.ofReal a < x → ENNReal.ofReal a ^ p * y ≤ z) :
    x ^ p * y ≤ z := by
  by_contra! hlt
  have hy : y ≠ 0 := by rintro rfl; simp at hlt
  have hz : z ≠ ∞ := hlt.ne_top
  rw [← ENNReal.div_lt_iff (.inl hy) (.inr hz),
    ← ENNReal.rpow_lt_rpow_iff (inv_pos.mpr hp), ENNReal.rpow_rpow_inv hp.ne'] at hlt
  obtain ⟨a, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
  have ha : 0 < (a : ℝ) := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le h₁)
  have he := (ENNReal.le_div_iff_mul_le (.inl hy) (.inr hz)).mpr (h a ha h₂)
  rw [← ENNReal.rpow_le_rpow_iff (inv_pos.mpr hp), ENNReal.rpow_rpow_inv hp.ne'] at he
  exact h₁.not_ge he

theorem distribution_le_weak (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * distribution μ f a ^ (1 / p) ≤ weak μ f p := by
  rw [mul_comm]
  apply rpow_mul_le_of_rat (one_div_pos.mpr hp)
  intro t ht h
  refine le_iSup_of_le (t : ℝ) (le_iSup_of_le ht ?_)
  rw [ENNReal.ofReal_rpow_of_pos ht]
  exact mul_le_mul_right ((lt_rearrangement_iff ha.le).mpr h).le _

/-- Countably many positive levels recover the full weak quantity. -/
theorem weak_eq_rat (hp : 0 < p) :
    weak μ f p = ⨆ (a : ℚ) (_ : 0 < (a : ℝ)),
      ENNReal.ofReal a * distribution μ f a ^ (1 / p) := by
  apply le_antisymm
  · refine iSup_le fun t => iSup_le fun ht => ?_
    rw [← ENNReal.ofReal_rpow_of_pos ht, mul_comm, ← ENNReal.rpow_one (rearrangement μ f t)]
    apply rpow_mul_le_of_rat zero_lt_one
    intro a ha h
    rw [ENNReal.rpow_one]
    exact le_iSup_of_le a (le_iSup_of_le ha (mul_le_mul_right
      (ENNReal.rpow_le_rpow ((lt_rearrangement_iff ha.le).mp h).le (one_div_pos.mpr hp).le) _))
  · exact iSup_le fun _ => iSup_le fun ha => distribution_le_weak μ f hp ha

theorem weak_eq_distribution (hp : 0 < p) :
    weak μ f p = ⨆ (a : ℝ) (_ : 0 < a),
      ENNReal.ofReal a * distribution μ f a ^ (1 / p) := by
  apply le_antisymm
  · rw [weak_eq_rat μ f hp]
    exact iSup_le fun a => iSup_le fun ha =>
      le_iSup_of_le (a : ℝ) (le_iSup_of_le ha le_rfl)
  · exact iSup_le fun _ => iSup_le fun ha => distribution_le_weak μ f hp ha

end Quantities

/-- The superlevel interval and weak exponent three for a section
magnitude, in the formulation of Lemma 31.17. -/
theorem magnitude_distribution (μ : Measure X) (m : X → ℝ≥0) :
    Antitone (distribution μ m) ∧
    (∀ a, ContinuousWithinAt (distribution μ m) (Ici a) a) ∧
    Antitone (rearrangement μ m) ∧ Measurable (rearrangement μ m) ∧
    (∀ a : ℝ, 0 ≤ a →
      {t : ℝ | 0 < t ∧ ENNReal.ofReal a < rearrangement μ m t} =
        {t : ℝ | 0 < t ∧ ENNReal.ofReal t < μ {x | a < (m x : ℝ)}}) ∧
    weak μ m 3 = ⨆ (a : ℝ) (_ : 0 < a),
      ENNReal.ofReal a * μ {x | a < (m x : ℝ)} ^ (1 / 3 : ℝ) :=
  ⟨antitone_distribution μ m, right_continuous μ m, antitone_rearrangement μ m,
    measurable_rearrangement μ m, fun _ ha => superlevel_set μ m ha,
    weak_eq_distribution μ m (by norm_num)⟩

/-- The normalization on a constant array restricted to a set. No
finiteness of its measure is needed, even for the zero array. -/
theorem one_indicator {E : Type*} [SeminormedAddCommGroup E] (μ : Measure X)
    (s : Set X) (c : E) (hp : 0 < p) :
    one μ (s.indicator fun _ => c) p =
      ENNReal.ofReal p * ENNReal.ofReal ‖c‖ * μ s ^ (1 / p) := by
  have he : (∫⁻ a in Ioi (0 : ℝ), distribution μ (s.indicator fun _ => c) a ^ (1 / p)) =
      ∫⁻ a in Ioi (0 : ℝ), (Iio ‖c‖).indicator (fun _ => μ s ^ (1 / p)) a := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro a ha
    change 0 < a at ha
    change μ {x | a < ‖s.indicator (fun _ => c) x‖} ^ (1 / p) = _
    by_cases h : a < ‖c‖
    · have hset : {x | a < ‖s.indicator (fun _ => c) x‖} = s := by
        ext x
        by_cases hx : x ∈ s <;> simp [hx, h, ha.not_gt]
      rw [hset, indicator_of_mem (mem_Iio.mpr h)]
    · have hset : {x | a < ‖s.indicator (fun _ => c) x‖} = ∅ := by
        ext x
        by_cases hx : x ∈ s <;> simp [hx, h, ha.not_gt]
      rw [hset, measure_empty, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp),
        indicator_of_notMem (show a ∉ Iio ‖c‖ from h)]
  rw [one_eq_distribution μ _ hp, he, setLIntegral_indicator measurableSet_Iio, inter_comm,
    Ioi_inter_Iio, setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm (μ s ^ _), mul_assoc]

end Curvature.Lorentz
