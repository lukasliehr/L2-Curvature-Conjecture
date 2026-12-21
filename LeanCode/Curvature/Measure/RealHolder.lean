import Curvature.Measure.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hölder in the real class norm

Lemma 9.4 (`st:xb-009:holder`). The products are given on the actual
representatives. The scalar estimate includes the two infinite endpoints.
-/

open Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Curvature

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {p q r : ℝ≥0∞}

/-- Scalar multiplication, for either real or complex normed spaces. -/
theorem holder_smul_classes {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (f : Lp 𝕜 p μ) (g : Lp E q μ) :
    ∃ h : Lp E r μ, (h : X → E) =ᵐ[μ] (fun x => f x • g x) ∧ ‖h‖ ≤ ‖f‖ * ‖g‖ := by
  obtain ⟨hm,_,_,hb⟩ := holder_of_ae_le_mul hpqr (Lp.memLp f) (Lp.memLp g)
    ((Lp.memLp f).1.smul (Lp.memLp g).1) zero_le_one
    (.of_forall fun x => by simp [norm_smul])
  exact ⟨hm.toLp _,hm.coeFn_toLp,by simpa only [Lp.toLp_coeFn,one_mul] using hb⟩

theorem holder_lengths_classes (hpqr : p⁻¹ + q⁻¹ = r⁻¹) (f : Lp E p μ) (g : Lp F q μ) :
    ∃ h : Lp ℝ r μ, (h : X → ℝ) =ᵐ[μ] (fun x => ‖f x‖ * ‖g x‖) ∧ ‖h‖ ≤ ‖f‖ * ‖g‖ := by
  obtain ⟨hm,_,hb⟩ := holder_norm_mul_norm hpqr (Lp.memLp f) (Lp.memLp g)
  exact ⟨hm.toLp _,hm.coeFn_toLp,by simpa only [Lp.toLp_coeFn] using hb⟩

theorem holder_nonneg_integral (f g : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Integrable (fun x => f x * g x) μ ∧ (∫ x, f x * g x ∂μ) ≤ ‖f‖ * ‖g‖ := by
  obtain ⟨u,he,hu⟩ := holder_smul_classes (r := 1)
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1) f g
  have hm := memLp_one_iff_integrable.mp ((Lp.memLp u).ae_eq he)
  refine ⟨hm,le_trans (le_of_eq ?_) hu⟩
  rw [Lp.norm_def,eLpNorm_congr_ae he,eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hm.1]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  exact (Real.norm_of_nonneg (mul_nonneg hx hy)).symm

end Curvature
