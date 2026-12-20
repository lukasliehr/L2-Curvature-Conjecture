import Curvature.Parabolic.Background.Bochner
import Curvature.Measure.Holder
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Real duals and measured norms

Definition 6.1 (`st:hilbert-a:conventions`). The closed unit ball produces
the correct norm also when there are no unit vectors. Extended norms are
used up to the point where a finite bound has been proved.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Curvature.Hilbert

section Operator

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem operator_norm (T : E →L[ℝ] F) :
    ‖T‖ = sSup {c : ℝ | ∃ v, ‖v‖ ≤ 1 ∧ ‖T v‖ = c} := by
  let S := {c : ℝ | ∃ v, ‖v‖ ≤ 1 ∧ ‖T v‖ = c}
  have hub : ∀ c ∈ S, c ≤ ‖T‖ := by
    rintro _ ⟨v, hv, rfl⟩
    exact T.unit_le_opNorm v hv
  have hb : BddAbove S := ⟨‖T‖, hub⟩
  have h₀ : (0 : ℝ) ∈ S := ⟨0, by simp⟩
  exact le_antisymm (ContinuousLinearMap.opNorm_le_of_unit_norm (le_csSup hb h₀)
    fun x hx => le_csSup hb ⟨x, hx.le, rfl⟩) (csSup_le ⟨0, h₀⟩ hub)

theorem dual_norm (L : StrongDual ℝ E) :
    ‖L‖ = sSup {c : ℝ | ∃ v, ‖v‖ ≤ 1 ∧ |L v| = c} := by
  simpa only [Real.norm_eq_abs] using operator_norm L

theorem bounded_linear (L : E →ₗ[ℝ] F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖L v‖ ≤ c * ‖v‖) :
    ∃ T : E →L[ℝ] F, T.toLinearMap = L ∧ ‖T‖ ≤ c ∧ ∀ v, ‖T v‖ ≤ ‖T‖ * ‖v‖ :=
  ⟨L.mkContinuous c h, rfl, L.mkContinuous_norm_le hc h, (L.mkContinuous c h).le_opNorm⟩

theorem second_countable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : SecondCountableTopology E ∧ SecondCountableTopology (E →L[ℝ] E) := by
  letI := FiniteDimensional.proper_real E
  letI := FiniteDimensional.proper_real (E →L[ℝ] E)
  exact ⟨inferInstance, inferInstance⟩

end Operator

section Lp

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {f g : X → E}

theorem finite_norm_formula (f : X → E) (hp : 1 ≤ p) (hfin : p < ∞) :
    eLpNorm f p μ = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p.toReal) ∂μ) ^ (1 / p.toReal) := by
  have eq (x : X) : ENNReal.ofReal (‖f x‖ ^ p.toReal) = ‖f x‖ₑ ^ p.toReal := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
  simp only [Parabolic.extended_norm_finite hp hfin f, eq]

theorem top_norm_formula (f : X → E) :
    eLpNorm f ∞ μ = sInf {c | ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ c} := by
  rw [Parabolic.extended_norm_top, essSup_eq_sInf]
  simp only [ae_iff, not_le]

theorem zero_measure (f : X → E) : eLpNorm f ∞ (0 : Measure X) = 0 := by simp

theorem norm_ae_le (hf : MemLp f ∞ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp]
  have h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ∞ μ := ENNReal.ae_le_essSup _
  filter_upwards [h] with x hx
  simpa using ENNReal.toReal_mono hf.eLpNorm_ne_top hx

theorem norm_classes (hf : MemLp f p μ) (hg : MemLp g p μ) :
    (hf.toLp f = hg.toLp g ↔ f =ᵐ[μ] g) ∧ ‖hf.toLp f‖ = (eLpNorm f p μ).toReal :=
  ⟨hf.toLp_eq_toLp_iff hg, Lp.norm_toLp _ _⟩

theorem class_representative [MeasurableSpace E] [BorelSpace E] (u : Lp E p μ) :
    ∃ f : X → E, Measurable f ∧ ∃ h : MemLp f p μ, h.toLp f = u :=
  ⟨u, (Lp.stronglyMeasurable u).measurable, Lp.memLp u, Lp.toLp_coeFn _ _⟩

theorem measurable_finite [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (hf : Measurable f) : MemLp f p μ ↔ eLpNorm f p μ < ∞ :=
  ⟨fun h => h.2, fun h => ⟨hf.aestronglyMeasurable, h⟩⟩

theorem truncations {A : Set X} (hA : MeasurableSet A) {u v : X → ℝ} (c : ℝ)
    (hu : Measurable u) (he : u =ᵐ[μ] v) :
    Measurable (A.indicator (fun _ => (1 : ℝ))) ∧ Measurable (fun x => min (u x) 0) ∧
    Measurable (fun x => max (u x - c) 0) ∧
    (fun x => min (u x) 0) =ᵐ[μ] (fun x => min (v x) 0) ∧
    (fun x => max (u x - c) 0) =ᵐ[μ] (fun x => max (v x - c) 0) :=
  ⟨measurable_const.indicator hA, hu.min measurable_const, (hu.sub_const c).max measurable_const,
    he.mono fun _ hx => by simp only [hx], he.mono fun _ hx => by simp only [hx]⟩

end Lp

end Curvature.Hilbert
