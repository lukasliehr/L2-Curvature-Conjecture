import Curvature.Elliptic.Conventions.Equations
import Curvature.Elliptic.Conventions.Integer

/-!
# Elliptic definitions and the first-order Sobolev estimate

Definition 7.9 and Lemma 7.10. The shared Fourier normalization, Borel
versions and weak tests use the same representatives on both sides of
each a.e. statement.
-/

noncomputable section

open MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology Distributions Real

namespace Curvature.Elliptic

open Sobolev Homogeneous

section Fourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem fourier_representatives {f : Field E} (hi : Integrable f) (hf : MemLp f 2) :
    Continuous (𝓕 f) ∧ Continuous (𝓕⁻ f) ∧
    ⇑(𝓕 (hf.toLp f) : L2Field E) =ᵐ[volume] 𝓕 f ∧
    ⇑(𝓕⁻ (hf.toLp f) : L2Field E) =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  obtain ⟨h₁,h₂⟩ := integral_plancherel hi hf
  refine ⟨hc, ?_, h₁.trans (Eventually.of_forall fun ξ ↦ (fourier_integral _ _).symm),
    h₂.trans (Eventually.of_forall fun ξ ↦ (fourierInv_integral _ _).symm)⟩
  rw [show 𝓕⁻ f = fun x ↦ 𝓕 f (-x) from funext (Real.fourierInv_eq_fourier_neg f)]
  exact hc.comp continuous_neg

end Fourier

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [InnerProductSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V] [FiniteDimensional ℝ V]

/-- `st:elliptic:H1-L6` with membership of the same class in the
homogeneous space and the same L² gradient. -/
theorem H1.l6 (u : H1 𝕜 V) :
    MemLp (⇑u.value) 6 ∧ eLpNorm (⇑u.value) 6 volume ≤ ENNReal.ofReal S * ‖u.gradient‖ₑ ∧
    ∃ v : Elliptic.DotH1 𝕜 V, ⇑v.value =ᵐ[volume] ⇑u.value ∧ v.gradient = u.gradient := by
  obtain ⟨h6,hb,v,hv,hg⟩ := Homogeneous.h1_l6 𝕜 (G := ⇑u.gradient) (Lp.memLp u.value)
    u.weak.2 (fun i ↦ (Lp.memLp u.gradient).eval_piLp i)
  rw [Lp.enorm_def]
  exact ⟨h6,hb,v,hv,Lp.ext hg⟩

def H1.six (u : H1 𝕜 V) : L6Field V := u.l6.1.toLp _

theorem H1.six_ae (u : H1 𝕜 V) : ⇑u.six =ᵐ[volume] ⇑u.value := u.l6.1.coeFn_toLp

theorem H1.six_norm (u : H1 𝕜 V) : ‖u.six‖ ≤ S * ‖u.gradient‖ := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (enorm_ne_top (x := u.gradient))) u.l6.2.1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal S₃_pos.le, toReal_enorm] at h
  rw [six,Lp.norm_toLp]
  exact h

theorem X.gradient_l6 (u : X 𝕜 V) :
    MemLp (⇑u.gradient) 6 ∧
      eLpNorm (⇑u.gradient) 6 volume ≤ ENNReal.ofReal S * ‖u.hessian‖ₑ := by
  obtain ⟨h6,hb,_⟩ := Homogeneous.h1_l6 𝕜 (G := ⇑u.hessian)
    (Lp.memLp u.gradient) u.weak_second.2 (fun i ↦ (Lp.memLp u.hessian).eval_piLp i)
  rw [Lp.enorm_def]
  exact ⟨h6,hb⟩

def X.gradientSix (u : X 𝕜 V) : L6Field (Form V) := u.gradient_l6.1.toLp _

theorem X.gradientSix_ae (u : X 𝕜 V) :
    ⇑u.gradientSix =ᵐ[volume] ⇑u.gradient := u.gradient_l6.1.coeFn_toLp

theorem X.sobolev (u : X 𝕜 V) :
    ‖u.value‖ ≤ S * ‖u.gradient‖ ∧ ‖u.gradientSix‖ ≤ S * ‖u.hessian‖ := by
  refine ⟨J_bound 𝕜 u.base,?_⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (enorm_ne_top (x := u.hessian))) u.gradient_l6.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal S₃_pos.le, toReal_enorm] at h
  rw [gradientSix,Lp.norm_toLp]
  exact h

end Curvature.Elliptic
