import Curvature.Analysis.FiniteHolder
import Curvature.Sequence.Holder.Calculus
import Curvature.Sequence.Holder.Integration
import Curvature.Sequence.Holder.Powers

/-!
# Norm interpolation and finite products

For `sc:sequence:holder`, use the extended Hölder inequality on
measurable scalar lengths. No measurability of the vector-valued
representatives or finiteness of any input norm is required. The
counting case also gives the explicit series and supremum formulas.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Sequence

variable {X ι : Type*} {V : Type*} [NormedAddCommGroup V]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p p₀ p₁ r : ℝ≥0∞} {q : ι → ℝ≥0∞} {θ : ℝ} {s : Finset ι}

section Measure

variable [MeasurableSpace X] {μ : Measure X}

/-- (b) The factors may take values in different normed spaces.
The reciprocal identity suffices even for infinite exponents. -/
theorem holder {f : ∀ i, X → E i} (hs : s.Nonempty)
    (he : ∑ i ∈ s, (q i)⁻¹ = r⁻¹) (hf : ∀ i ∈ s, Measurable (fun x => ‖f i x‖)) :
    eLpNorm (fun x => ∏ i ∈ s, ‖f i x‖) r μ ≤ ∏ i ∈ s, eLpNorm (f i) (q i) μ := by
  simpa only [eLpNorm_norm] using eLpNorm_finset_prod_le (μ := μ)
    (f := fun i x => ‖f i x‖) hs he (fun i hi => (hf i hi).aestronglyMeasurable)

/-- Raising the length to a positive power, including p = ∞. -/
theorem power_norm (f : X → V) {a : ℝ} (ha : 0 < a) :
    eLpNorm (fun x => ‖f x‖ ^ a) (p / ENNReal.ofReal a) μ = eLpNorm f p μ ^ a := by
  rw [eLpNorm_norm_rpow f ha, ENNReal.div_mul_cancel
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top]

/-- (a) The zero weights are handled before dividing the exponents.
In particular, the endpoint cases do not require a finite norm. -/
theorem interpolation {f : X → V} (hf : Measurable (fun x => ‖f x‖))
    (hθ : θ ∈ Icc (0:ℝ) 1)
    (he : ENNReal.ofReal (1-θ) / p₀ + ENNReal.ofReal θ / p₁ = p⁻¹) :
    eLpNorm f p μ ≤ eLpNorm f p₀ μ ^ (1-θ) * eLpNorm f p₁ μ ^ θ := by
  rcases hθ.1.eq_or_lt with h₀ | h₀
  · subst θ
    have hp : p₀ = p := by simpa using congrArg Inv.inv he
    simp [hp]
  rcases hθ.2.eq_or_lt with h₁ | h₁
  · subst θ
    have hp : p₁ = p := by simpa using congrArg Inv.inv he
    simp [hp]
  have ha := sub_pos.mpr h₁
  haveI : ENNReal.HolderTriple (p₀ / ENNReal.ofReal (1-θ)) (p₁ / ENNReal.ofReal θ) p :=
    ⟨by rwa [ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl (ENNReal.ofReal_pos.mpr ha).ne'),
      ENNReal.inv_div (.inl ENNReal.ofReal_ne_top) (.inl (ENNReal.ofReal_pos.mpr h₀).ne')]⟩
  have hm := eLpNorm_smul_le_mul_eLpNorm (μ := μ) (p := p₀ / ENNReal.ofReal (1-θ))
    (q := p₁ / ENNReal.ofReal θ) (r := p)
    (hf.pow_const θ).aestronglyMeasurable (hf.pow_const (1-θ)).aestronglyMeasurable
  have hp : (fun x => ‖f x‖ ^ (1-θ)) • (fun x => ‖f x‖ ^ θ) = fun x => ‖f x‖ := by
    funext x
    change ‖f x‖ ^ (1-θ) * ‖f x‖ ^ θ = ‖f x‖
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) ha.le h₀.le,
      sub_add_cancel,Real.rpow_one]
  rwa [hp,eLpNorm_norm,power_norm f ha,power_norm f h₀] at hm

end Measure

/-- The extended ℓᵖ size, on an arbitrary index set. -/
def ell (p : ℝ≥0∞) (f : X → V) : ℝ≥0∞ :=
  if p = ∞ then ⨆ x, ‖f x‖ₑ else (∑' x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal)

theorem ell_two (f : X → V) : ell 2 f = ellTwo (fun x => ‖f x‖ₑ) := by
  simp [ell,ellTwo]

theorem ell_top (f : X → V) : ell ∞ f = ⨆ x, ‖f x‖ₑ := by simp [ell]

theorem ell_empty [IsEmpty X] (f : X → V) (hp : 1 ≤ p) : ell p f = 0 := by
  by_cases h : p = ∞
  · simp [h,ell_top]
  · have hm := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' h
    simp [ell,h,ENNReal.zero_rpow_of_pos (inv_pos.mpr hm)]

theorem count_eq_ell [MeasurableSpace X] [MeasurableSingletonClass X] (f : X → V)
    (hp : 1 ≤ p) : eLpNorm f p Measure.count = ell p f := by
  by_cases h : p = ∞
  · rw [h,eLpNorm_exponent_top,eLpNormEssSup_count,ell_top]
  rw [ell,if_neg h,eLpNorm_eq_lintegral_rpow_enorm_toReal
    (zero_lt_one.trans_le hp).ne' h,lintegral_count]

/-- (c) Counting measure on the power set. All sequences of lengths
are measurable, including the empty and finite cases. -/
theorem count_interpolation [Countable X] (f : X → V)
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p) (hθ : θ ∈ Icc (0:ℝ) 1)
    (he : ENNReal.ofReal (1-θ) / p₀ + ENNReal.ofReal θ / p₁ = p⁻¹) :
    ell p f ≤ ell p₀ f ^ (1-θ) * ell p₁ f ^ θ := by
  letI : MeasurableSpace X := ⊤
  rw [← count_eq_ell f hp,← count_eq_ell f hp₀,← count_eq_ell f hp₁]
  exact interpolation (measurable_of_countable _) hθ he

theorem count_holder [Countable X] (f : ∀ i, X → E i) (hs : s.Nonempty)
    (hr : 1 ≤ r) (hq : ∀ i ∈ s, 1 ≤ q i) (he : ∑ i ∈ s, (q i)⁻¹ = r⁻¹) :
    ell r (fun x => ∏ i ∈ s, ‖f i x‖) ≤ ∏ i ∈ s, ell (q i) (f i) := by
  letI : MeasurableSpace X := ⊤
  rw [← count_eq_ell _ hr]
  exact (holder (f := f) hs he (fun _ _ => measurable_of_countable _)).trans_eq
    (Finset.prod_congr rfl fun i hi => count_eq_ell _ (hq i hi))

end Curvature.Sequence
