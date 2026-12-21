import Curvature.Analysis.Lorentz.Distribution

/-!
# Measurability of Lorentz sizes on varying slices

Part 18, `st:cartan-wave:slab`, step 3. Use only the Borel dependence
of the positive rational superlevel measures. The carrier and measure
of a slice may depend on the parameter.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Curvature.Lorentz

/-- Countable representation by testing positive rational heights. -/
theorem rearrangement_eq_rat {Y E : Type*} [MeasurableSpace Y] [NNNorm E] (μ : Measure Y)
    (f : Y → E) (t : ℝ) :
    rearrangement μ f t =
      ⨆ (a : ℚ) (_ : 0 < (a : ℝ)),
        if ENNReal.ofReal t < distribution μ f a then ENNReal.ofReal a else 0 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨a, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    have ha : 0 < (a : ℝ) := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le h₁)
    apply h₁.not_ge
    refine le_iSup_of_le a (le_iSup_of_le ha ?_)
    rw [if_pos ((lt_rearrangement_iff ha.le).mp h₂)]
    exact le_rfl
  · refine iSup_le fun a => iSup_le fun ha => ?_
    split_ifs with h
    · exact ((lt_rearrangement_iff ha.le).mpr h).le
    · exact zero_le

variable {J E : Type*} [MeasurableSpace J] [NNNorm E]
    {X : J → Type*} [∀ τ, MeasurableSpace (X τ)]
    {μ : ∀ τ, Measure (X τ)} {f : ∀ τ, X τ → E}
    (h : ∀ a : ℚ, 0 < (a : ℝ) → Measurable (fun τ => distribution (μ τ) (f τ) a))

include h

theorem measurable_rearrangement_slices :
    Measurable (fun z : J × ℝ => rearrangement (μ z.1) (f z.1) z.2) := by
  simp_rw [rearrangement_eq_rat]
  exact Measurable.iSup fun a => Measurable.iSup fun ha =>
    Measurable.ite (measurableSet_lt measurable_snd.ennreal_ofReal ((h a ha).comp measurable_fst))
      measurable_const measurable_const

theorem measurable_two_slices (p : ℝ) :
    Measurable (fun τ => two (μ τ) (f τ) p) := by
  simp_rw [two_eq]
  refine Measurable.pow_const (Measurable.lintegral_prod_right ?_) _
  exact ((measurable_snd.pow_const (2 / p - 1)).ennreal_ofReal).mul
    ((measurable_rearrangement_slices h).pow_const 2)

theorem measurable_weak_slices {p : ℝ} (hp : 0 < p) :
    Measurable (fun τ => weak (μ τ) (f τ) p) := by
  simp_rw [weak_eq_rat _ _ hp]
  exact Measurable.iSup fun a => Measurable.iSup fun ha =>
    measurable_const.mul ((h a ha).pow_const (1 / p))

end Curvature.Lorentz
