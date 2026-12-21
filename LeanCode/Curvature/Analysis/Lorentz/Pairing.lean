import Curvature.Analysis.Lorentz.Distribution

/-!
# Hardy–Littlewood rearrangement and Lorentz pairing

Part 3, Theorem 11.23 (`sc:cz:Lorentz-pairing`). The extended integral
allows zero and infinite factors. All comparisons are on measurable
magnitudes, so the two pointwise targets may differ.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Curvature.Lorentz

variable {X E F : Type*} [MeasurableSpace X] [NNNorm E] [NNNorm F]
    {μ : Measure X} {f : X → E} {g : X → F}

/-- Integrate a pair of layers, measuring their intersection. -/
theorem layer_cake_pair (μ : Measure X) [SFinite μ] {u v : X → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) :
    (∫⁻ x, u x * v x ∂μ) =
      ∫⁻ b in Ioi (0 : ℝ), ∫⁻ a in Ioi (0 : ℝ),
        μ ({x | ENNReal.ofReal a < u x} ∩ {x | ENNReal.ofReal b < v x}) := by
  rw [weighted_layer_cake μ hu hv]
  refine lintegral_congr fun b => ?_
  have h := weighted_layer_cake (μ.restrict {x | ENNReal.ofReal b < v x})
    (w := fun _ => 1) measurable_const hu
  simpa only [one_mul, setLIntegral_const,
    Measure.restrict_apply' (measurableSet_lt measurable_const hv)] using h

/-- On the ray the two superlevels are nested, saturating the bound by
the smaller of their measures. -/
theorem rearrangement_inequality [SFinite μ]
    (hf : Measurable (fun x => ‖f x‖ₑ)) (hg : Measurable (fun x => ‖g x‖ₑ)) :
    (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤
      ∫⁻ t in Ioi (0 : ℝ), rearrangement μ f t * rearrangement μ g t := by
  rw [layer_cake_pair μ hf hg, layer_cake_pair _ (measurable_rearrangement μ f)
    (measurable_rearrangement μ g)]
  refine setLIntegral_mono' measurableSet_Ioi fun b hb =>
    setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
  change 0 < a at ha
  change 0 < b at hb
  rw [Measure.restrict_apply' measurableSet_Ioi, inter_comm _ (Ioi _)]
  change μ ({x | ENNReal.ofReal a < (‖f x‖₊ : ℝ≥0∞)} ∩
      {x | ENNReal.ofReal b < (‖g x‖₊ : ℝ≥0∞)}) ≤ volume {t : ℝ | 0 < t ∧
        ENNReal.ofReal a < rearrangement μ f t ∧ ENNReal.ofReal b < rearrangement μ g t}
  simp only [ENNReal.ofReal_lt_coe_iff ha.le, ENNReal.ofReal_lt_coe_iff hb.le,
    lt_rearrangement_iff ha.le, lt_rearrangement_iff hb.le, ← lt_min_iff]
  rw [volume_interval]
  exact le_min (measure_mono inter_subset_left) (measure_mono inter_subset_right)

/-- The positive ray weight has a finite, nonzero inverse. This step
does not divide by either Lorentz size. -/
theorem rearrangement_le_weak (μ : Measure X) (f : X → E) (p : ℝ) {t : ℝ} (ht : 0 < t) :
    rearrangement μ f t ≤ ENNReal.ofReal (t ^ (-(1 / p))) * weak μ f p := by
  have he : ENNReal.ofReal (t ^ (-(1 / p))) * ENNReal.ofReal (t ^ (1 / p)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht,
      neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  calc
    rearrangement μ f t = ENNReal.ofReal (t ^ (-(1 / p))) *
        (ENNReal.ofReal (t ^ (1 / p)) * rearrangement μ f t) := by
          rw [← mul_assoc, he, one_mul]
    _ ≤ _ := by
      apply mul_le_mul_right
      exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

theorem pairing [SFinite μ] {p : ℝ} (hp : 1 < p)
    (hf : Measurable (fun x => ‖f x‖ₑ)) (hg : Measurable (fun x => ‖g x‖ₑ)) :
    (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤ one μ f p * weak μ g (p / (p - 1)) := by
  refine (rearrangement_inequality hf hg).trans ?_
  have hm : Measurable (fun t : ℝ =>
      ENNReal.ofReal (t ^ (1 / p - 1)) * rearrangement μ f t) :=
    ((measurable_id.pow_const _).ennreal_ofReal).mul (measurable_rearrangement μ f)
  rw [one, ← lintegral_mul_const _ hm]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have he : -(1 / (p / (p - 1))) = 1 / p - 1 := by
    rw [one_div, inv_div]
    field_simp
    ring
  have h := rearrangement_le_weak μ g (p / (p - 1)) (mem_Ioi.mp ht)
  rw [he] at h
  rw [mul_comm _ (rearrangement μ f t), mul_assoc]
  exact mul_le_mul_right h _

/-- The two conjugate pairs used in dimension three. -/
theorem pairing_three [SFinite μ]
    (hf : Measurable (fun x => ‖f x‖ₑ)) (hg : Measurable (fun x => ‖g x‖ₑ)) :
    (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤ one μ f (3/2) * weak μ g 3 ∧
    (∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ) ≤ one μ f 3 * weak μ g (3/2) := by
  have h := pairing (μ := μ) (show (1 : ℝ) < 3/2 by norm_num) hf hg
  have h' := pairing (μ := μ) (show (1 : ℝ) < 3 by norm_num) hf hg
  rw [show (3/2 : ℝ) / (3/2 - 1) = 3 by norm_num] at h
  rw [show (3 : ℝ) / (3 - 1) = 3/2 by norm_num] at h'
  exact ⟨h, h'⟩

end Curvature.Lorentz
