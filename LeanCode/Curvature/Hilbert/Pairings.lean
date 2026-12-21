import Curvature.Measure.RealHolder
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integral pairings on arbitrary representatives of Lᵖ classes

Lemma 6.7 (`st:fe006-1:pairings`). The representing functions may be
changed independently. Absolute integrability and the real integral
bound hold for every such choice.
-/

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Hilbert
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem scalar_pairing (hpq : p⁻¹ + q⁻¹ = 1) {f : Lp ℝ p μ} {g : Lp ℝ q μ}
    {F G : X → ℝ} (hf : F =ᵐ[μ] f) (hg : G =ᵐ[μ] g) :
    ∃ h : Lp ℝ 1 μ, (fun x => F x * G x) =ᵐ[μ] h ∧ Integrable (fun x => F x * G x) μ ∧
      |∫ x, F x * G x ∂μ| ≤ (∫ x, |F x * G x| ∂μ) ∧
      (∫ x, |F x * G x| ∂μ) = ‖h‖ ∧ ‖h‖ ≤ ‖f‖ * ‖g‖ := by
  obtain ⟨h,hh,hb⟩ := holder_smul_classes (r := 1) (by rwa [inv_one]) f g
  have he : (fun x => F x * G x) =ᵐ[μ] h := (hf.mul hg).trans hh.symm
  have hi := memLp_one_iff_integrable.mp ((Lp.memLp h).ae_eq he.symm)
  refine ⟨h,he,hi,?_,?_,hb⟩
  · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
      (fun x => F x * G x)
  · rw [Lp.norm_def,eLpNorm_congr_ae he.symm,eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm hi.1]
    simp only [Real.norm_eq_abs]

theorem inner_pairing {f g : Lp E 2 μ} {F G : X → E}
    (hf : F =ᵐ[μ] f) (hg : G =ᵐ[μ] g) :
    Integrable (fun x => ⟪F x,G x⟫) μ ∧ ⟪f,g⟫ = (∫ x, ⟪F x,G x⟫ ∂μ) ∧
      (∫ x, |⟪F x,G x⟫| ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have he : (fun x => ⟪F x,G x⟫) =ᵐ[μ] fun x => ⟪f x,g x⟫ := by
    filter_upwards [hf,hg] with x hx hy using by rw [hx,hy]
  have hi := (L2.integrable_inner f g).congr he.symm
  refine ⟨hi,(L2.inner_def f g).trans (integral_congr_ae he.symm),?_⟩
  obtain ⟨u,hu,hb⟩ := holder_lengths_classes (r := 1)
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1) f g
  have ha := memLp_one_iff_integrable.mp ((Lp.memLp u).ae_eq hu)
  have heq : (∫ x, ‖‖f x‖ * ‖g x‖‖ ∂μ) = ‖u‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae hu,eLpNorm_one_eq_lintegral_enorm,
      ← integral_norm_eq_lintegral_enorm ha.1]
  refine (integral_mono_ae hi.abs ha.norm ?_).trans (heq.trans_le hb)
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,Real.norm_of_nonneg (by positivity)]
  exact abs_real_inner_le_norm _ _

end Curvature.Hilbert
