import Curvature.Analysis.Lorentz.Slices
import Curvature.Measure.MaskBackground
import Curvature.Measure.Representative
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Measurability of slice norms for a measurable family of measures

Definition 122.7 (`st:cartan-wave:slab`), Steps 2 and 3. Measurability
of the endpoint follows by testing every open upper ray directly. For
the two Lorentz quantities we use the rational superlevels, which work
also for zero total mass or infinite norms.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Cartan.Mixed

variable {X J : Type*} [MeasurableSpace X] [MeasurableSpace J]
    {μ : J → Measure X} {m : X → ℝ≥0}

theorem upper_ray (ν : Measure X) (f : X → ℝ≥0∞) (r : ℝ≥0∞) :
    r < essSup f ν ↔ 0 < ν {x | r < f x} := by
  rw [← not_le, pos_iff_ne_zero,not_iff_not]
  constructor
  · intro h
    exact measure_mono_null (fun x hx => lt_of_le_of_lt h hx) (meas_essSup_lt (μ := ν) (f := f))
  · intro h
    refine essSup_le_of_ae_le _ ?_
    change ∀ᵐ x ∂ν, f x ≤ r
    simpa only [ae_iff,not_le] using h

theorem measurable_essSup (hμ : Measurable μ) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun t => essSup f (μ t)) := by
  refine measurable_of_Ioi fun r => ?_
  have he : (fun t => essSup f (μ t)) ⁻¹' Ioi r = {t | 0 < μ t {x | r < f x}} :=
    Set.ext fun _ => upper_ray _ _ _
  rw [he]
  exact measurableSet_lt measurable_const
    ((Measure.measurable_coe (measurableSet_lt measurable_const hf)).comp hμ)

theorem measurable_lp (hμ : Measurable μ) {F : Type*} [TopologicalSpace F]
    [ContinuousENorm F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {f : X → F} (hf : Measurable f) (p : ℝ≥0∞) :
    Measurable (fun t => eLpNorm f p (μ t)) := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hi : p = ∞
  · subst p
    simp only [eLpNorm_exponent_top,eLpNormEssSup]
    exact measurable_essSup hμ hf.enorm
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hi]
  exact ((Measure.measurable_lintegral (hf.enorm.pow_const p.toReal)).comp hμ).pow_const (1 / p.toReal)

theorem measurable_superlevel (hμ : Measurable μ) (hm : Measurable m) (r : ℝ) :
    Measurable (fun t => Lorentz.distribution (μ t) m r) :=
  (Measure.measurable_coe
    (measurableSet_lt (measurable_const (a := r)) (measurable_coe_nnreal_real.comp hm))).comp hμ

theorem measurable_lorentz (hμ : Measurable μ) (hm : Measurable m) :
    Measurable (fun z : J × ℝ => Lorentz.rearrangement (μ z.1) m z.2) ∧
    Measurable (fun t => Lorentz.weak (μ t) m 3) ∧ Measurable (fun t => Lorentz.two (μ t) m 6) := by
  have he : ∀ a : ℚ, 0 < (a : ℝ) → Measurable (fun t => Lorentz.distribution (μ t) m a) :=
    fun a _ => measurable_superlevel hμ hm a
  exact ⟨Lorentz.measurable_rearrangement_slices (X := fun _ => X) (f := fun _ => m) he,
    Lorentz.measurable_weak_slices (X := fun _ => X) (f := fun _ => m) he (by norm_num),
    Lorentz.measurable_two_slices (X := fun _ => X) (f := fun _ => m) he 6⟩

end Curvature.Cartan.Mixed
