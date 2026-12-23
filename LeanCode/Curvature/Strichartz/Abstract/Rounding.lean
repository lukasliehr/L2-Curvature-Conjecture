import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Simple approximants below a complex function

Used in the proof of Theorem `sc:strichartz:TTstar`. The positive and negative parts of
both components are approximated from below by simple functions. The sign of each component is
preserved, so the pairing of the function with its approximant dominates the squared absolute
value of the approximant, as for the rounding maps of the text.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate Topology

noncomputable section

namespace Curvature.Strichartz.Abstract

variable {Z : Type*} [MeasurableSpace Z]

/-- Approximation of both signed parts of a real function from below. -/
def approximant (r : Z → ℝ) (n : ℕ) : SimpleFunc Z ℝ :=
  (SimpleFunc.eapprox (fun z => ENNReal.ofReal (r z)) n).map ENNReal.toReal -
    (SimpleFunc.eapprox (fun z => ENNReal.ofReal (-r z)) n).map ENNReal.toReal

theorem approximant_part {r : Z → ℝ} (hr : Measurable r) (n : ℕ) (z : Z) :
    (SimpleFunc.eapprox (fun z => ENNReal.ofReal (r z)) n z).toReal ≤ max (r z) 0 := by
  have h : SimpleFunc.eapprox (fun z => ENNReal.ofReal (r z)) n z ≤ ENNReal.ofReal (r z) := by
    rw [← SimpleFunc.iSup_eapprox_apply hr.ennreal_ofReal z]
    exact le_iSup (fun n => SimpleFunc.eapprox (fun z => ENNReal.ofReal (r z)) n z) n
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq ENNReal.toReal_ofReal'

theorem approximant_sq {r : Z → ℝ} (hr : Measurable r) (n : ℕ) (z : Z) :
    approximant r n z ^ 2 ≤ r z * approximant r n z := by
  have h₁ := approximant_part hr n z
  have h₂ := approximant_part hr.neg n z
  have h₃ : 0 ≤ (SimpleFunc.eapprox (fun z => ENNReal.ofReal (r z)) n z).toReal :=
    ENNReal.toReal_nonneg
  have h₄ : 0 ≤ (SimpleFunc.eapprox (fun z => ENNReal.ofReal (-r z)) n z).toReal :=
    ENNReal.toReal_nonneg
  simp only [Pi.neg_apply] at h₂
  change ((SimpleFunc.eapprox (fun z => ENNReal.ofReal (r z)) n z).toReal -
    (SimpleFunc.eapprox (fun z => ENNReal.ofReal (-r z)) n z).toReal) ^ 2 ≤
    r z * ((SimpleFunc.eapprox (fun z => ENNReal.ofReal (r z)) n z).toReal -
      (SimpleFunc.eapprox (fun z => ENNReal.ofReal (-r z)) n z).toReal)
  generalize (SimpleFunc.eapprox (fun z => ENNReal.ofReal (r z)) n z).toReal = p at *
  generalize (SimpleFunc.eapprox (fun z => ENNReal.ofReal (-r z)) n z).toReal = q at *
  rcases le_total 0 (r z) with h | h
  · rw [max_eq_left h] at h₁
    rw [max_eq_right (by linarith)] at h₂
    have hq : q = 0 := le_antisymm h₂ h₄
    rw [hq]
    nlinarith
  · rw [max_eq_right h] at h₁
    rw [max_eq_left (by linarith)] at h₂
    have hp : p = 0 := le_antisymm h₁ h₃
    rw [hp]
    nlinarith

theorem approximant_tendsto {r : Z → ℝ} (hr : Measurable r) (z : Z) :
    Tendsto (fun n => approximant r n z) atTop (𝓝 (r z)) := by
  have h₁ := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (SimpleFunc.tendsto_eapprox hr.ennreal_ofReal z)
  have h₂ := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (SimpleFunc.tendsto_eapprox hr.neg.ennreal_ofReal z)
  have h := h₁.sub h₂
  rw [ENNReal.toReal_ofReal',ENNReal.toReal_ofReal'] at h
  have he : max (r z) 0 - max ((-r) z) 0 = r z := by
    rw [Pi.neg_apply]
    rcases le_total 0 (r z) with h | h
    · rw [max_eq_left h,max_eq_right (by linarith)]; ring
    · rw [max_eq_right h,max_eq_left (by linarith)]; ring
  rw [he] at h
  exact h

/-- Componentwise approximation of a complex function. -/
def complexApproximant (v : Z → ℂ) (n : ℕ) : SimpleFunc Z ℂ :=
  (SimpleFunc.pair (approximant (fun z => (v z).re) n) (approximant (fun z => (v z).im) n)).map
    fun p => ⟨p.1,p.2⟩

theorem complexApproximant_sq {v : Z → ℂ} (hv : Measurable v) (n : ℕ) (z : Z) :
    ‖complexApproximant v n z‖ ^ 2 ≤ (v z * conj (complexApproximant v n z)).re := by
  have h₁ := approximant_sq (r := fun z => (v z).re) (Complex.measurable_re.comp hv) n z
  have h₂ := approximant_sq (r := fun z => (v z).im) (Complex.measurable_im.comp hv) n z
  have he : complexApproximant v n z =
      ⟨approximant (fun z => (v z).re) n z,approximant (fun z => (v z).im) n z⟩ := rfl
  rw [he,← Complex.normSq_eq_norm_sq,Complex.normSq_mk,Complex.mul_re,Complex.conj_re,
    Complex.conj_im]
  dsimp only at h₁ h₂ ⊢
  linarith

theorem complexApproximant_le {v : Z → ℂ} (hv : Measurable v) (n : ℕ) (z : Z) :
    ‖complexApproximant v n z‖ ≤ ‖v z‖ := by
  have h := (complexApproximant_sq hv n z).trans (Complex.re_le_norm _)
  rw [norm_mul,Complex.norm_conj,sq] at h
  rcases (norm_nonneg (complexApproximant v n z)).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h h₀

theorem complexApproximant_tendsto {v : Z → ℂ} (hv : Measurable v) (z : Z) :
    Tendsto (fun n => complexApproximant v n z) atTop (𝓝 (v z)) := by
  have h₁ := (Complex.continuous_ofReal.tendsto _).comp
    (approximant_tendsto (Complex.measurable_re.comp hv) z)
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp
    (approximant_tendsto (Complex.measurable_im.comp hv) z)
  have h := h₁.add (h₂.mul_const Complex.I)
  refine (h.congr fun n => ?_).trans (le_of_eq (congrArg 𝓝 (Complex.re_add_im (v z))))
  exact (Complex.mk_eq_add_mul_I _ _).symm

end Curvature.Strichartz.Abstract
