import Mathlib.Analysis.Complex.Basic
import Curvature.Measure.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Hölder inequalities for coefficient rows

Lemmas `st:xb-083:holder` and `st:xb-084:product-norms`. Use the
actual representatives throughout. The extended inequalities
require no finiteness. For finite inputs the real bounds use the
real values of the extended norms, including at the endpoints.
-/

open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate
noncomputable section

namespace Curvature.Initial.RowHolder

variable {X E F G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : X → E} {g : X → F} {h : X → G} {p q r : ℝ≥0∞}

theorem extended (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ)
    (hdom : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ * ‖g x‖) :
    eLpNorm h r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  letI : ENNReal.HolderTriple p q r := ⟨hpqr⟩
  simpa only [ENNReal.ofReal_one,one_mul] using
    eLpNorm_le_mul_of_ae_le_mul (p := p) (q := q) (r := r) (h := h)
      hf hg zero_le_one (by simpa only [one_mul] using hdom)

theorem holder (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hf : MemLp f p μ) (hg : MemLp g q μ)
    (hh : AEStronglyMeasurable h μ) (hdom : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ * ‖g x‖) :
    MemLp h r μ ∧ eLpNorm h r μ ≤ eLpNorm f p μ * eLpNorm g q μ ∧
      (eLpNorm h r μ).toReal ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  have he := extended hpqr hf.1 hg.1 hdom
  have ht := ENNReal.mul_lt_top hf.2 hg.2
  exact ⟨⟨hh,he.trans_lt ht⟩,he,(ENNReal.toReal_mono ht.ne he).trans_eq ENNReal.toReal_mul⟩

theorem integral [NormedSpace ℝ G] [CompleteSpace G]
    (hpq : p⁻¹ + q⁻¹ = 1) (hf : MemLp f p μ) (hg : MemLp g q μ)
    (hh : AEStronglyMeasurable h μ) (hdom : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ * ‖g x‖) :
    Integrable h μ ∧
      ‖∫ x, h x ∂μ‖ ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  obtain ⟨hm,_,hb⟩ := holder (r := 1) (hpq.trans (inv_one.symm)) hf hg hh hdom
  refine ⟨memLp_one_iff_integrable.mp hm,(norm_integral_le_integral_norm h).trans ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm hh] at hb
  exact hb

theorem two (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hdom : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ * ‖g x‖) :
    eLpNorm h 1 μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ :=
  extended (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1) hf hg hdom

theorem four (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hdom : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ * ‖g x‖) :
    eLpNorm h 2 μ ≤ eLpNorm f 4 μ * eLpNorm g 4 μ :=
  by
    letI : ENNReal.HolderTriple 4 4 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    exact extended (ENNReal.HolderTriple.inv_add_inv_eq_inv 4 4 2) hf hg hdom

theorem product_norms (hp : p ∈ ({2,4} : Set ℝ≥0∞)) (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun x => ‖f x‖ * ‖g x‖) (p/2) μ ∧
    eLpNorm (fun x => ‖f x‖ * ‖g x‖) (p/2) μ ≤ eLpNorm f p μ * eLpNorm g p μ ∧
    (eLpNorm (fun x => ‖f x‖ * ‖g x‖) (p/2) μ).toReal ≤
      (eLpNorm f p μ).toReal * (eLpNorm g p μ).toReal := by
  refine holder ?_ hf hg (hf.1.norm.fun_mul hg.1.norm) (.of_forall fun x => by simp [norm_mul])
  simp only [mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl <;>
    rw [← two_mul,ENNReal.inv_div (by norm_num) (by norm_num),ENNReal.div_eq_inv_mul,mul_comm]

theorem scalar {𝕜 : Type*} [RCLike 𝕜] {f g : X → 𝕜}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ ∧
    ‖∫ x, f x * g x ∂μ‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal :=
  integral (ENNReal.HolderConjugate.inv_add_inv_eq_one 2 2) hf hg (hf.1.fun_mul hg.1) (.of_forall fun _ => (norm_mul ..).le)

theorem conjugate {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * conj (g x)) μ ∧
    ‖∫ x, f x * conj (g x) ∂μ‖ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal :=
  integral (ENNReal.HolderConjugate.inv_add_inv_eq_one 2 2) hf hg (hf.1.fun_mul hg.1.star)
    (.of_forall fun _ => by simp)

end Curvature.Initial.RowHolder
