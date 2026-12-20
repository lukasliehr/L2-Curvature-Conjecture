import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Hölder's inequality for products dominated by lengths

Part 2, Lemma 7.2 (`st:xb-007:holder`). The extended estimate does not need
finiteness. Only after proving the upper bound finite do we pass to the real
norms of the corresponding `Lp` classes. The reciprocal identity is the
field of `ENNReal.HolderTriple`, including all endpoint cases.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace Curvature

variable {X E F G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {f : X → E} {g : X → F} {h : X → G} {p q r : ℝ≥0∞}

/-- Extended seminorm bound for an a.e. dominated output. -/
theorem eLpNorm_le_mul_of_ae_le_mul [ENNReal.HolderTriple p q r]
    (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ∀ᵐ x ∂μ, ‖h x‖ ≤ c * ‖f x‖ * ‖g x‖) :
    eLpNorm h r μ ≤ ENNReal.ofReal c * eLpNorm f p μ * eLpNorm g q μ := by
  calc
    _ ≤ eLpNorm (fun x ↦ c * ‖f x‖ * ‖g x‖) r μ := eLpNorm_mono_ae_real hdom
    _ ≤ _ := by
      let C : ℝ≥0 := ⟨c, hc⟩
      have hcoe : ENNReal.ofReal c = C := ENNReal.ofReal_coe_nnreal (p := C)
      rw [hcoe]
      apply eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm hf hg
        (fun u v ↦ c * ‖u‖ * ‖v‖) C
      exact .of_forall fun x ↦ (Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg hc (norm_nonneg (f x))) (norm_nonneg (g x)))).le

/-- Lemma 7.2, general part. The same output has finite seminorm and satisfies
the real class bound. No relation between the three target groups is required. -/
theorem holder_of_ae_le_mul (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hf : MemLp f p μ) (hg : MemLp g q μ)
    (hh : AEStronglyMeasurable h μ) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ∀ᵐ x ∂μ, ‖h x‖ ≤ c * ‖f x‖ * ‖g x‖) :
    ∃ hm : MemLp h r μ,
      eLpNorm h r μ ≤ ENNReal.ofReal c * eLpNorm f p μ * eLpNorm g q μ ∧
      ENNReal.ofReal c * eLpNorm f p μ * eLpNorm g q μ < ∞ ∧
      ‖hm.toLp h‖ ≤ c * ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  letI : ENNReal.HolderTriple p q r := ⟨hpqr⟩
  have hb := eLpNorm_le_mul_of_ae_le_mul (p := p) (q := q) (r := r)
    hf.1 hg.1 hc hdom
  have hfin := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := c)) hf.2) hg.2
  refine ⟨⟨hh, hb.trans_lt hfin⟩, hb, hfin, ?_⟩
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using
    ENNReal.toReal_mono hfin.ne hb

/-- Lemma 7.2, product of lengths. -/
theorem holder_norm_mul_norm (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (hf : MemLp f p μ)
    (hg : MemLp g q μ) :
    ∃ hm : MemLp (fun x ↦ ‖f x‖ * ‖g x‖) r μ,
      eLpNorm (fun x ↦ ‖f x‖ * ‖g x‖) r μ ≤ eLpNorm f p μ * eLpNorm g q μ ∧
      ‖hm.toLp _‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hs : AEStronglyMeasurable (fun x ↦ ‖f x‖ * ‖g x‖) μ := hf.1.norm.mul hg.1.norm
  have hdom : ∀ᵐ x ∂μ, ‖‖f x‖ * ‖g x‖‖ ≤ 1 * ‖f x‖ * ‖g x‖ :=
    .of_forall fun x ↦ by simp [norm_mul]
  obtain ⟨hm, hb, _, hn⟩ := holder_of_ae_le_mul hpqr hf hg hs zero_le_one hdom
  exact ⟨hm, by simpa using hb, by simpa using hn⟩

end Curvature
