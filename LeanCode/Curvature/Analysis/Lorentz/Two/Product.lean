import Curvature.Analysis.Lorentz.Two.Distribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Products in L^{r,1}

Lemma 11.24 (st:cz-a:lorentz-two). The product-size argument
uses extended thresholds. The strict superlevel of an infinite
threshold is empty, so the rearrangement inequality also handles
the case of an infinite threshold paired with a zero threshold.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Lorentz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {E F G : Type*} [NNNorm E] [NNNorm F] [NNNorm G]
    {f : X → E} {g : X → F} {u : X → G} {p q r t : ℝ}

theorem superlevel_rearrangement (μ : Measure X) (f : X → E) (t : ℝ) :
    μ {x | rearrangement μ f t < ‖f x‖ₑ} ≤ ENNReal.ofReal t := by
  by_cases hh : rearrangement μ f t = ∞
  · simp [hh]
  let a := (rearrangement μ f t).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have he : ENNReal.ofReal a = rearrangement μ f t := ENNReal.ofReal_toReal hh
  have hm : μ {x | rearrangement μ f t < ‖f x‖ₑ} = distribution μ f a := by
    change μ {x | rearrangement μ f t < (‖f x‖₊ : ℝ≥0∞)} = _
    rw [← he,distribution]
    simp only [ENNReal.ofReal_lt_coe_iff ha]
  rw [hm]
  exact le_of_not_gt fun h => ((lt_rearrangement_iff ha).mpr h).ne he

theorem rearrangement_mul (h : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ) (ht : 0 < t) :
    rearrangement μ u (2*t) ≤ rearrangement μ f t * rearrangement μ g t := by
  let a := rearrangement μ f t * rearrangement μ g t
  by_cases ha : a = ∞
  · exact le_top.trans_eq ha.symm
  have hm : distribution μ u a.toReal ≤ ENNReal.ofReal (2*t) := by
    let V := {x | rearrangement μ f t < ‖f x‖ₑ}
    let W := {x | rearrangement μ g t < ‖g x‖ₑ}
    have hs : {x | a.toReal < (‖u x‖₊ : ℝ)} ≤ᵐ[μ] (V ∪ W : Set X) := by
      filter_upwards [h] with x hx
      intro hu
      by_contra hn
      have hf : ‖f x‖ₑ ≤ rearrangement μ f t := le_of_not_gt fun hv => hn (Or.inl hv)
      have hg : ‖g x‖ₑ ≤ rearrangement μ g t := le_of_not_gt fun hw => hn (Or.inr hw)
      have hh : ENNReal.ofReal a.toReal < ‖u x‖ₑ :=
        (ENNReal.ofReal_lt_coe_iff ENNReal.toReal_nonneg).mpr hu
      rw [ENNReal.ofReal_toReal ha] at hh
      exact hh.not_ge (hx.trans (mul_le_mul' hf hg))
    rw [two_mul,ENNReal.ofReal_add ht.le ht.le]
    exact (measure_mono_ae hs).trans ((measure_union_le _ _).trans
      (add_le_add (superlevel_rearrangement μ f t) (superlevel_rearrangement μ g t)))
  exact le_of_not_gt fun hh => hm.not_gt
    ((lt_rearrangement_iff ENNReal.toReal_nonneg).mp ((ENNReal.ofReal_toReal ha).trans_lt hh))

/-- Absorb half the logarithmic density into each factor. -/
def halfWeight (μ : Measure X) (f : X → E) (p t : ℝ) :=
  ENNReal.ofReal (t ^ (1 / p - 1/2)) * rearrangement μ f t

theorem measurable_halfWeight (μ : Measure X) (f : X → E) (p : ℝ) :
    Measurable (halfWeight μ f p) :=
  (measurable_id.pow_const _).ennreal_ofReal.mul (measurable_rearrangement μ f)

theorem halfWeight_two (μ : Measure X) (f : X → E) (p : ℝ) :
    (∫⁻ t in Ioi (0:ℝ), halfWeight μ f p t ^ (2:ℝ)) ^ (1/2:ℝ) = two μ f p := by
  rw [two_eq]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  dsimp only
  rw [halfWeight,ENNReal.rpow_two,mul_pow,← ENNReal.ofReal_pow (Real.rpow_nonneg ht.le _),
    ← Real.rpow_mul_natCast ht.le,show (1/p-1/2) * (↑(2:ℕ) : ℝ) = 2/p-1 by push_cast; ring]

theorem halfWeight_pair (μ : Measure X) (f : X → E) (g : X → F) (p q : ℝ) :
    (∫⁻ t in Ioi (0:ℝ), halfWeight μ f p t * halfWeight μ g q t) ≤ two μ f p * two μ g q := by
  rw [← halfWeight_two μ f p,← halfWeight_two μ g q]
  exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
    (measurable_halfWeight μ f p).aemeasurable (measurable_halfWeight μ g q).aemeasurable

theorem double_substitution (F : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioi (0:ℝ), F s) = ∫⁻ t in Ioi (0:ℝ), 2 * F (2*t) := by
  let L : ℝ → ℝ := fun t => 2*t
  have hd (t) : HasDerivAt L 2 t := by
    simpa [L] using (hasDerivAt_id' t).const_mul (2:ℝ)
  have he : L '' Ioi 0 = Ioi 0 := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mem_Ioi.mpr (mul_pos two_pos (mem_Ioi.mp ht))
    · exact fun hs => ⟨s/2,mem_Ioi.mpr (half_pos (mem_Ioi.mp hs)),by unfold L; ring⟩
  have hi : InjOn L (Ioi 0) := fun _ _ _ _ h => mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h
  have H := lintegral_image_eq_lintegral_abs_deriv_mul (f := L) (f' := fun _ => 2)
    measurableSet_Ioi (fun t _ => (hd t).hasDerivWithinAt) hi F
  rw [he] at H
  simpa only [abs_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_ofNat] using H

theorem two_product_bound (he : 1/r = 1/p + 1/q)
    (h : ∀ᵐ x ∂μ, ‖u x‖ₑ ≤ ‖f x‖ₑ * ‖g x‖ₑ) :
    one μ u r ≤ (2:ℝ≥0∞) ^ (1/r) * (two μ f p * two μ g q) := by
  rw [one,double_substitution]
  refine le_trans ?_ (mul_le_mul_right (halfWeight_pair μ f g p q) _)
  have hm : Measurable (fun t => halfWeight μ f p t * halfWeight μ g q t) :=
    (measurable_halfWeight μ f p).mul (measurable_halfWeight μ g q)
  rw [← lintegral_const_mul _ hm]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  have hc : (2:ℝ≥0∞) * ENNReal.ofReal ((2*t) ^ (1/r-1)) =
      (2:ℝ≥0∞) ^ (1/r) *
        (ENNReal.ofReal (t ^ (1/p-1/2)) * ENNReal.ofReal (t ^ (1/q-1/2))) := by
    rw [← ENNReal.ofReal_ofNat,ENNReal.ofReal_rpow_of_pos (by norm_num : (0:ℝ) < 2),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)]
    congr 1
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht.le,← mul_assoc,← Real.rpow_add ht,
      show 1/p-1/2+(1/q-1/2) = 1/r-1 from by linarith,
      Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
    field_simp
  rw [← mul_assoc,hc]
  exact (mul_le_mul_right (rearrangement_mul h ht) _).trans_eq (by unfold halfWeight; ac_rfl)

end Curvature.Lorentz
