import Curvature.Fourier.TimeSlices.Restriction

/-!
# Pointwise evaluation of a Bochner integral of slices

Lemma 4.41 (`st:fourier:integrate-slices`). Equality is tested on
arbitrary sets of finite measure, including null sets. The joint
version of the kernel need agree with the L² sections only almost
everywhere in the outer variable.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Fourier.TimeSlices
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false


variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {f : X × Y → E} {F : X → Lp E 2 ν}

omit [NormedSpace ℝ E] [CompleteSpace E] [SigmaFinite μ] [SigmaFinite ν] in
theorem mixed_finite (hF : Integrable F μ) (he : ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] F x) :
    mixedSize ν μ 2 (f ∘ Prod.swap) < ⊤ := by
  refine lt_of_eq_of_lt (b := ∫⁻ x, ‖F x‖ₑ ∂μ) ?_ (hasFiniteIntegral_iff_enorm.mp hF.2)
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rw [Lp.enorm_def,← eLpNorm_congr_ae hx,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  rfl

omit [NormedSpace ℝ E] [CompleteSpace E] [SigmaFinite μ] in
theorem finite_product (hF : Integrable F μ) (hf : StronglyMeasurable f)
    (he : ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] F x) {C : Set Y} (hC : ν C < ⊤) :
    Integrable f (μ.prod (ν.restrict C)) := by
  have hh : ∀ᵐ x ∂μ, MemLp (fun y => f (x,y)) 2 ν :=
    he.mono fun x hx => (Lp.memLp (F x)).ae_eq hx.symm
  refine (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨hh.mono fun _ hx => finite_integral hx hC,?_⟩
  refine (hF.norm.const_mul (ν C ^ (1 / 2 : ℝ)).toReal).mono'
    (hf.aestronglyMeasurable.norm.integral_prod_right') ?_
  filter_upwards [he,hh] with x hx hx'
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _),Lp.norm_def,
    ← eLpNorm_congr_ae hx]
  exact finite_norm hx' hC

theorem integrate_joint (hF : Integrable F μ) (hf : StronglyMeasurable f)
    (he : ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] F x) :
    (∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ) ∧
    MemLp (fun y => ∫ x, f (x,y) ∂μ) 2 ν ∧
    (fun y => ∫ x, f (x,y) ∂μ) =ᵐ[ν] ⇑(∫ x, F x ∂μ) := by
  have h := mixed_integral (by norm_num : (1:ℝ≥0∞) ≤ 2) (by norm_num)
    (hf.comp_measurable measurable_swap).aestronglyMeasurable (mixed_finite hF he)
  have hm : MemLp (fun y => ∫ x, f (x,y) ∂μ) 2 ν := h.2.2.2.1
  refine ⟨h.2.2.1,hm,?_⟩
  symm
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ hC => finite_integral (Lp.memLp _) hC) (fun _ _ hC => finite_integral hm hC) ?_
  intro C _ hC
  refine ((restriction (E := E) hC).integral_comp_comm hF).symm.trans ?_
  refine Eq.trans (integral_congr_ae ?_) (integral_integral_swap
    (f := fun x y => f (x,y)) (finite_product hF hf he hC))
  filter_upwards [he] with x hx
  exact integral_congr_ae (ae_restrict_of_ae hx.symm)

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] {ψ : X → 𝕜}

theorem integrate_slices (hF : AEStronglyMeasurable F μ) (hf : StronglyMeasurable f)
    (he : ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] F x)
    (hψ : StronglyMeasurable ψ)
    (hi : Integrable (fun x => ‖ψ x‖ * ‖F x‖) μ) :
    Integrable (fun x => ψ x • F x) μ ∧
    (∀ᵐ y ∂ν, Integrable (fun x => ψ x • f (x,y)) μ) ∧
    MemLp (fun y => ∫ x, ψ x • f (x,y) ∂μ) 2 ν ∧
    (fun y => ∫ x, ψ x • f (x,y) ∂μ) =ᵐ[ν] ⇑(∫ x, ψ x • F x ∂μ) := by
  have hh : Integrable (fun x => ψ x • F x) μ := by
    refine ⟨hψ.aestronglyMeasurable.smul hF,?_⟩
    rw [← hasFiniteIntegral_norm_iff]
    simpa only [norm_smul] using hi.2
  refine ⟨hh,integrate_joint hh ((hψ.comp_measurable measurable_fst).smul hf) ?_⟩
  filter_upwards [he] with x hx
  exact (hx.const_smul (ψ x)).trans (Lp.coeFn_smul ..).symm

theorem integrate_pair (hF : MemLp F 2 μ) (hf : StronglyMeasurable f)
    (he : ∀ᵐ x ∂μ, (fun y => f (x,y)) =ᵐ[ν] F x)
    (hψ : StronglyMeasurable ψ) (hp : MemLp ψ 2 μ) :
    Integrable (fun x => ψ x • F x) μ ∧
    (∀ᵐ y ∂ν, Integrable (fun x => ψ x • f (x,y)) μ) ∧
    MemLp (fun y => ∫ x, ψ x • f (x,y) ∂μ) 2 ν ∧
    (fun y => ∫ x, ψ x • f (x,y) ∂μ) =ᵐ[ν] ⇑(∫ x, ψ x • F x ∂μ) :=
  integrate_slices hF.1 hf he hψ (hp.norm.integrable_mul hF.norm)

end Curvature.Fourier.TimeSlices
