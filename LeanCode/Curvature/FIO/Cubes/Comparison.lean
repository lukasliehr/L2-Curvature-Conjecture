import Curvature.FIO.Cubes.Kernel

/-!
# Comparing the phase integral with the flat Fourier inverse

Lemma 26.5 (`fio:cubes`). A compactly supported weight equal to one
on the phase discrepancy suffices for the Gram identity. The uncut
inverse integral supplies the reference L² class.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.FIO.Cubes

open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Initial.PhaseExponential (e)
open Fourier.Normalization (representative)
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def flat (x ξ : X) := ⟪x,ξ⟫

theorem flat_measurable : Measurable (Function.uncurry flat) :=
  (continuous_fst.inner continuous_snd : Continuous (Function.uncurry flat)).measurable

theorem flat_eq (f : D) : phase flat f = representative 1 (⇑f.val) := by
  funext x
  rw [Fourier.Normalization.representative_apply]
  simp only [Nat.cast_ofNat,one_mul,phase,normalization,flat,e,smul_eq_mul]

theorem flat_continuous (f : D) : Continuous (phase flat f) := by
  rw [flat_eq]
  exact Fourier.Normalization.continuous_pos (Initial.Bounds.integrable f)

theorem flat_ae (f : D) : ⇑(frequency.symm f.val) =ᵐ[volume] phase flat f := by
  rw [flat_eq]
  have hh := (Initial.Coercivity.scalar_integrals (Initial.Bounds.integrable f)
    (Lp.memLp f.val)).2.2
  rwa [Lp.toLp_coeFn] at hh

theorem phase_mem {Φ : X → X → ℝ} {K : Set X} (hk : IsCompact K)
    (he : ∀ x ∉ K, ∀ ξ, Φ x ξ = flat x ξ)
    (f : D) (hc : Continuous (phase Φ f)) : MemLp (phase Φ f) 2 := by
  have hh : HasCompactSupport (phase Φ f - phase flat f) := by
    refine HasCompactSupport.of_support_subset_isCompact hk fun x hx => ?_
    by_contra hm
    exact hx (sub_eq_zero.mpr (by simp only [phase,he x hm]))
  have hf := (Lp.memLp (frequency.symm f.val)).ae_eq (flat_ae f)
  simpa only [sub_add_cancel] using
    (((hc.sub (flat_continuous f)).memLp_of_hasCompactSupport hh (μ := volume) (p := 2)).add hf)

theorem energy {f : Scalar} {g : X → ℂ} (hg : ⇑f =ᵐ[volume] g) :
    Integrable (fun x => g x * star (g x)) ∧
      (∫ x, g x * star (g x)) = (‖f‖:ℂ)^2 := by
  have he : (fun x => f x * star (f x)) =ᵐ[volume] fun x => g x * star (g x) :=
    hg.mono fun _ h => by simp only [h]
  refine ⟨Integrable.congr ?_ he,?_⟩
  · have h := L2.integrable_inner (𝕜 := ℂ) f f
    simpa only [RCLike.inner_apply] using! h
  · rw [← integral_congr_ae he,← pairing_integral,Sobolev.pairing,inner_self_eq_norm_sq_to_K]
    rfl

theorem energy_real {f : Scalar} {g : X → ℂ} (hg : ⇑f =ᵐ[volume] g) :
    (∫ x, ‖g x‖ ^ 2) = ‖f‖^2 := by
  have hm := (Lp.memLp f).ae_eq hg
  have he : lpNorm g 2 volume = ‖f‖ := by
    rw [← toReal_eLpNorm hm.1,← eLpNorm_congr_ae hg,Lp.norm_def]
  rw [← he,lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hm.1]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm

variable {Φ : X → X → ℝ} {χ : X → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) (hχ : Continuous χ)
    (hk : HasCompactSupport χ)

include hΦ hχ hk in
theorem kernel_difference (G : X → X → ℂ)
    (hg : ∀ ξ ζ, ξ ≠ 0 → ζ ≠ 0 → G ξ ζ = kernel Φ χ ξ ζ - kernel flat χ ξ ζ)
    (he : ∀ x, χ x = 1 ∨ ∀ ξ, Φ x ξ = flat x ξ)
    (f : D) (v : Scalar) (hv : ⇑v =ᵐ[volume] phase Φ f)
    (hc : Continuous (phase Φ f)) :
    ‖v‖^2 = ‖f.val‖^2 +
      Complex.re (∫ p : X × X, G p.1 p.2 * f.val p.1 * star (f.val p.2)) := by
  have h₀ := kernel_formula hΦ hχ hk f
  have h₁ := kernel_formula flat_measurable hχ hk f
  have ha : Integrable (fun x => (χ x : ℂ) * (phase Φ f x * star (phase Φ f x))) :=
    ((Complex.continuous_ofReal.comp hχ).mul (hc.mul hc.star)).integrable_of_hasCompactSupport (hk.comp_left
      (show Complex.ofReal 0 = 0 from rfl) |>.mul_right)
  have hb : Integrable (fun x => (χ x : ℂ) * (phase flat f x * star (phase flat f x))) :=
    ((Complex.continuous_ofReal.comp hχ).mul ((flat_continuous f).mul (flat_continuous f).star)).integrable_of_hasCompactSupport
      ((hk.comp_left (show Complex.ofReal 0 = 0 from rfl)).mul_right)
  have hf : (∫ p : X × X, G p.1 p.2 * f.val p.1 * star (f.val p.2)) =
      (‖v‖:ℂ)^2 - (‖f.val‖:ℂ)^2 := by
    rw [← frequency.symm.norm_map f.val,← (energy hv).2,← (energy (flat_ae f)).2,
      ← integral_sub (energy hv).1 (energy (flat_ae f)).1]
    refine Eq.trans ?_ (b := (∫ x, (χ x : ℂ) * (phase Φ f x * star (phase Φ f x))) -
      (∫ x, (χ x : ℂ) * (phase flat f x * star (phase flat f x)))) ?_
    · rw [h₀.2,h₁.2,← integral_sub h₀.1 h₁.1]
      refine integral_congr_ae ?_
      rw [Measure.volume_eq_prod]
      have h := Measure.ae_ne (volume : Measure X) 0
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
        Measure.quasiMeasurePreserving_snd.ae h] with z h₂ h₃
      rw [hg _ _ h₂ h₃,sub_mul,sub_mul]
    · rw [← integral_sub ha hb]
      refine integral_congr_ae (.of_forall fun x => ?_)
      rcases he x with hx|hx
      · simp [hx]
      · simp [phase,hx]
  rw [hf,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.ofReal_re]
  ring

end Curvature.FIO.Cubes
