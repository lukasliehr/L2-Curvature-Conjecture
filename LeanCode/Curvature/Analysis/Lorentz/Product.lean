import Curvature.Analysis.Lorentz.Pairing
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# A weak–strong Lorentz product in L²

Part 6, Lemma 31.18 (`st:strichartz-abs-a:lorentz-product`). The
pointwise product estimate uses only measurable finite magnitudes.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Curvature.Lorentz

variable {X E F G : Type*} [MeasurableSpace X] [NNNorm E] [NNNorm F] [ENorm G]
    {μ : Measure X} {f : X → E} {g : X → F} {u : X → G}

theorem rearrangement_sq (μ : Measure X) (f : X → E) (t : ℝ) :
    rearrangement μ (fun x => ‖f x‖₊ ^ 2) t = rearrangement μ f t ^ 2 := by
  apply eq_of_forall_lt_iff
  intro b
  by_cases hb : b = ∞
  · simp [hb]
  have ha := ENNReal.toReal_nonneg (a := b)
  have he : distribution μ (fun x => ‖f x‖₊ ^ 2) b.toReal =
      distribution μ f (Real.sqrt b.toReal) := by
    unfold distribution
    congr 1
    ext x
    simp only [mem_setOf_eq, NNReal.nnnorm_eq_self, NNReal.coe_pow,
      Real.sqrt_lt ha (NNReal.coe_nonneg _)]
  have hs : ENNReal.ofReal b.toReal = ENNReal.ofReal (Real.sqrt b.toReal) ^ 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt ha]
  rw [← ENNReal.ofReal_toReal hb, lt_rearrangement_iff ha, he, hs,
    ← ENNReal.rpow_two, ← ENNReal.rpow_two, ENNReal.rpow_lt_rpow_iff two_pos,
    lt_rearrangement_iff (Real.sqrt_nonneg _)]

/-- Chebyshev's bound on the strict superlevel, including infinite values. -/
theorem weak_le_eLpNorm (μ : Measure X) (hf : Measurable (fun x => ‖f x‖ₑ))
    {p : ℝ} (hp : 0 < p) : weak μ f p ≤ eLpNorm f (ENNReal.ofReal p) μ := by
  rw [weak_eq_distribution μ f hp]
  refine iSup_le fun a => iSup_le fun ha => ?_
  let s := {x | ENNReal.ofReal a < ‖f x‖ₑ}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hf
  have hd : distribution μ f a = μ s := by
    change μ {x | a < (‖f x‖₊ : ℝ)} = μ {x | ENNReal.ofReal a < (‖f x‖₊ : ℝ≥0∞)}
    simp only [ENNReal.ofReal_lt_coe_iff ha.le]
  calc
    _ = eLpNorm (s.indicator fun _ => ENNReal.ofReal a) (ENNReal.ofReal p) μ := by
      rw [hd, eLpNorm_indicator_const hs (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top, enorm_eq_self, ENNReal.toReal_ofReal hp.le]
    _ ≤ _ := by
      apply eLpNorm_mono_enorm
      intro x
      rw [enorm_eq_self]
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
        exact le_of_lt hx
      · rw [indicator_of_notMem hx]
        exact zero_le

theorem weak_three_le (μ : Measure X) (hf : Measurable (fun x => ‖f x‖ₑ)) :
    weak μ f 3 ≤ eLpNorm f 3 μ := by
  simpa using weak_le_eLpNorm μ hf (show (0 : ℝ) < 3 by norm_num)

private theorem sq_pair [SFinite μ]
    (hf : Measurable (fun x => ‖f x‖ₑ)) (hg : Measurable (fun x => ‖g x‖ₑ)) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 * ‖g x‖ₑ ^ 2 ∂μ) ≤
      ∫⁻ t in Ioi (0 : ℝ), rearrangement μ f t ^ 2 * rearrangement μ g t ^ 2 := by
  have h := rearrangement_inequality (μ := μ) (f := fun x => ‖f x‖₊ ^ 2)
    (g := fun x => ‖g x‖₊ ^ 2) (hf.pow_const 2) (hg.pow_const 2)
  simp_rw [rearrangement_sq] at h
  exact h

theorem product_bound [SFinite μ]
    (hf : Measurable (fun x => ‖f x‖ₑ)) (hg : Measurable (fun x => ‖g x‖ₑ))
    (h : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ) :
    eLpNorm u 2 μ ≤ weak μ f 3 * two μ g 6 := by
  have he : eLpNorm u 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := u) (μ := μ) (p := 2) two_ne_zero
  rw [← ENNReal.rpow_le_rpow_iff (show 0 < (2 : ℝ) by norm_num), he]
  calc
    _ ≤ ∫⁻ x, ‖f x‖ₑ ^ 2 * ‖g x‖ₑ ^ 2 ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [h] with x hx
      rw [← mul_pow, ← ENNReal.rpow_two]
      exact ENNReal.rpow_le_rpow hx (by norm_num)
    _ ≤ _ := (sq_pair hf hg).trans <| by
      have hm : Measurable (fun t : ℝ =>
          ENNReal.ofReal (t ^ (-2/3 : ℝ)) * rearrangement μ g t ^ 2) :=
        (measurable_id.pow_const _).ennreal_ofReal.mul ((measurable_rearrangement μ g).pow_const _)
      rw [ENNReal.rpow_two, mul_pow, ← ENNReal.rpow_two (two μ g 6), six_two,
        one_div, ENNReal.rpow_inv_rpow two_ne_zero, ← lintegral_const_mul _ hm]
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      change 0 < t at ht
      have hh := ENNReal.rpow_le_rpow (rearrangement_le_weak μ f 3 ht) (show 0 ≤ (2 : ℝ) by norm_num)
      rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow,
        ← ENNReal.ofReal_pow (Real.rpow_nonneg ht.le _), ← Real.rpow_mul_natCast ht.le,
        show -(1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = -2/3 by norm_num] at hh
      rw [← mul_assoc, mul_comm (weak μ f 3 ^ 2)]
      exact mul_le_mul_left hh _

theorem product [SFinite μ]
    (hf : Measurable (fun x => ‖f x‖ₑ)) (hg : Measurable (fun x => ‖g x‖ₑ)) :
    eLpNorm (fun x => ‖f x‖ₑ * ‖g x‖ₑ) 2 μ ≤ weak μ f 3 * two μ g 6 :=
  product_bound hf hg (.of_forall fun _ => le_rfl)

theorem product_memLp [SFinite μ] [TopologicalSpace G]
    (hf : Measurable (fun x => ‖f x‖ₑ)) (hg : Measurable (fun x => ‖g x‖ₑ))
    (hu : AEStronglyMeasurable u μ) (h : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ)
    (hfin : weak μ f 3 * two μ g 6 < ∞) : MemLp u 2 μ :=
  ⟨hu, (product_bound hf hg h).trans_lt hfin⟩

end Curvature.Lorentz
