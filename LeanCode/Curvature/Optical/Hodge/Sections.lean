import Curvature.Optical.Estimates.Measure
import Curvature.Sharp.Background.Measures
import Curvature.Sharp.Setting.Basic

/-!
# Sections of the planar slab

Lemma 71.4 (`st:fe095-1:sections`). The time measure may either
be restricted volume on the real line, as in `Sharp.slab`, or Borel
volume on the closed interval subtype. Equality for the completed
product needs no measurability assumptions on the two maps.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Hodge
open Sharp (X)

def intervalMeasure (T : ℝ) : Measure (Icc 0 T) :=
  (volume : Measure ℝ).comap Subtype.val

theorem interval_mass (T : ℝ) : intervalMeasure T univ = ENNReal.ofReal T := by
  have H := Measure.Subtype.volume_univ (measurableSet_Icc (a := (0:ℝ)) (b := T)).nullMeasurableSet
  exact H.trans (by rw [Real.volume_Icc,sub_zero])

instance (T : ℝ) : IsFiniteMeasure (intervalMeasure T) :=
  ⟨by rw [interval_mass]; exact ENNReal.ofReal_lt_top⟩

variable {J : Type*} [MeasurableSpace J] {μ : Measure J} [SFinite μ]

theorem sections {H : J × X → ℝ≥0∞} (h : Measurable H) :
    Measurable (fun t => ∫⁻ x, H (t,x)) ∧
    Measurable (fun x => ∫⁻ t, H (t,x) ∂μ) ∧
    (∫⁻ t, ∫⁻ x, H (t,x) ∂volume ∂μ) = (∫⁻ z, H z ∂μ.prod volume) ∧
    (∫⁻ z, H z ∂μ.prod volume) = ∫⁻ x, ∫⁻ t, H (t,x) ∂μ ∂volume := by
  obtain ⟨h₁,h₂⟩ := Sharp.Background.section_right (μ := μ) (ν := volume) h
  exact ⟨h₁,Sharp.Background.section_left h,h₂.symm,lintegral_prod_symm _ h.aemeasurable⟩

theorem sections_finite {H : J × X → ℝ≥0∞} (h : Measurable H)
    (hi : ∫⁻ z, H z ∂μ.prod volume < ⊤) :
    (∀ᵐ t ∂μ, ∫⁻ x, H (t,x) < ⊤) ∧ (∀ᵐ x ∂volume, ∫⁻ t, H (t,x) ∂μ < ⊤) := by
  obtain ⟨hl,hr,el,er⟩ := sections (μ := μ) h
  exact ⟨ae_finite_of_lintegral_lt_top hl (el.trans_lt hi),
    ae_finite_of_lintegral_lt_top hr (er.symm.trans_lt hi)⟩

theorem sections_eq {V : Type*} {u v : J × X → V}
    (h : u =ᵐ[(μ.prod volume).completion] v) :
    (∀ᵐ t ∂μ, (fun x => u (t,x)) =ᵐ[volume] (fun x => v (t,x))) ∧
    (∀ᵐ x ∂volume, (fun t => u (t,x)) =ᵐ[μ] (fun t => v (t,x))) := by
  have hh : ∀ᵐ z ∂μ.prod volume, u z = v z := h
  exact ⟨Measure.ae_ae_of_ae_prod hh, Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh)⟩

end Curvature.Optical.Hodge
