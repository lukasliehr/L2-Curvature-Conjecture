import Curvature.Bel.Cutoff.Measure
import Curvature.Measure.RealHolder
import Curvature.Optical.Estimates.Dominated
import Curvature.Optical.Estimates.Holder
import Curvature.Parabolic.Background.Bochner
import Mathlib.MeasureTheory.Function.Holder

/-!
# Product and convergence rules on a face

Remark 77.1, `st:sharp-bootstrap:scalar-lapse:background`.
Use `Bel.Cutoff.tonelli` for both orders of the extended integral and
`Bel.Cutoff.dominated_sequence` for the sequence form of dominated
convergence. The filter form below keeps the exceptional null set
inside the eventual quantifier. The scalar action is mathlib's
heterogeneous multiplication of Lᵖ classes.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Curvature.Optical.Products

variable {X Y E F ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {l : Filter ι} [l.IsCountablyGenerated]

/-- The same representative supplies the section criterion and both
Bochner integral equalities. This includes complex Banach targets
regarded as real spaces. -/
theorem bochner [SFinite μ] [SFinite ν] [NormedSpace ℝ E] [CompleteSpace E]
    {h : X × Y → E} (hm : AEStronglyMeasurable h (μ.prod ν)) :
    (Integrable h (μ.prod ν) ↔ (∀ᵐ x ∂μ, Integrable (fun y => h (x,y)) ν) ∧
      Integrable (fun x => ∫ y, ‖h (x,y)‖ ∂ν) μ) ∧
    (Integrable h (μ.prod ν) →
      (∫ z, h z ∂μ.prod ν) = (∫ x, ∫ y, h (x,y) ∂ν ∂μ) ∧
      (∫ z, h z ∂μ.prod ν) = ∫ y, ∫ x, h (x,y) ∂μ ∂ν) :=
  ⟨integrable_prod_iff hm,fun hi => (Bel.Cutoff.fubini hi).2.2⟩

theorem dominated [NormedSpace ℝ E] [CompleteSpace E] {u : ι → X → E}
    {f : X → E} {b : X → ℝ} (hb : Integrable b μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (u i) μ)
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x‖ ≤ b x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (f x))) :
    (∀ᶠ i in l, Integrable (u i) μ) ∧
    Tendsto (fun i => ∫ x, u i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
  ⟨(hm.and hd).mono fun _ h => hb.mono' h.1 h.2, Bel.Cutoff.dominated_filter hb hm hd ht⟩

theorem integral_norm [NormedSpace ℝ E] [CompleteSpace E] {h : X → E} (hi : Integrable h μ) :
    Integrable (fun x => ‖h x‖) μ ∧ ‖∫ x, h x ∂μ‖ ≤ ∫ x, ‖h x‖ ∂μ :=
  ⟨hi.norm, Parabolic.integral_bound h⟩

theorem dominated_classes {u : ι → Lp E 2 μ} {v : Lp E 2 μ} {b : X → ℝ}
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) l (𝓝 (v x)))
    (hb : Integrable b μ) (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖u i x - v x‖ ^ 2 ≤ b x) :
    Tendsto u l (𝓝 v) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (dominated_l2_classes ht hb hd)

theorem representative {p : ℝ≥0∞} (u : Lp E p μ) :
    AEStronglyMeasurable u μ ∧ eLpNorm u p μ < ∞ ∧
    (p = ∞ → ‖u‖ = (essSup (fun x => ‖u x‖ₑ) μ).toReal) := by
  refine ⟨(Lp.memLp u).1,(Lp.memLp u).2,?_⟩
  rintro rfl
  rw [Lp.norm_def,eLpNorm_exponent_top,eLpNormEssSup_eq_essSup_enorm]

/-- `HolderTriple p q r` is the reciprocal identity, including infinite
exponents. Only the target of scalar multiplication needs a vector space. -/
theorem scalar_action {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (f : Lp 𝕜 p μ) (g : Lp E q μ) :
    (f • g : Lp E r μ) =ᵐ[μ] (fun x => f x • g x) ∧
      ‖(f • g : Lp E r μ)‖ ≤ ‖f‖ * ‖g‖ :=
  ⟨Lp.coeFn_lpSMul f g,Lp.norm_smul_le f g⟩

theorem cauchy_schwarz (f : Lp E 2 μ) (g : Lp F 2 μ) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) μ ∧
      (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  obtain ⟨h,he,hb⟩ := holder_lengths_classes (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1) f g
  have hi := memLp_one_iff_integrable.mp ((Lp.memLp h).ae_eq he)
  refine ⟨hi,le_trans (le_of_eq ?_) hb⟩
  rw [Lp.norm_def,eLpNorm_congr_ae he,eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hi.1]
  exact integral_congr_ae (.of_forall fun x => (Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm)

theorem finite_comparisons {A : Set X} (ha : MeasurableSet A) (hf : μ A < ⊤) :
    (∀ u : Lp E 6 μ, ∃ hm : MemLp (A.indicator ⇑u) 2 μ,
      ‖hm.toLp _‖ ≤ (μ A).toReal ^ (1/3:ℝ) * ‖u‖) ∧
    (∀ u : Lp E 2 μ, ∃ hm : MemLp (A.indicator ⇑u) 1 μ,
      ‖hm.toLp _‖ ≤ Real.sqrt (μ A).toReal * ‖u‖) := by
  constructor
  · have h := finite_measure_holder (E := E) ha hf (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (2:ℝ) < 6)
    rwa [ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat,
      show (1/2:ℝ) - 1/6 = 1/3 by norm_num] at h
  · have h := finite_measure_holder (E := E) ha hf (le_refl (1:ℝ)) (by norm_num : (1:ℝ) < 2)
    rwa [ENNReal.ofReal_ofNat, ENNReal.ofReal_one,
      show (1/1:ℝ) - 1/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow] at h

end Curvature.Optical.Products
