import Curvature.Initial.Antipodal.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Symmetry of the directional momentum

Use whole-space integration by parts on smooth representatives. The
direction for the second input is reversed to match the two positive
multipliers in the gap estimate.
-/

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Initial.Antipodal
open Angular (Space)
open FIO (Scalar)

theorem symmetry {f g : Space → ℂ} (e : Space)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    {F G F₁ G₁ : Scalar} (hv : ⇑F =ᵐ[volume] f) (hw : ⇑G =ᵐ[volume] g)
    (hd : (fun x => fderiv ℝ f x e) =ᵐ[volume] fun x => Complex.I * F₁ x)
    (hk : (fun x => fderiv ℝ g x (-e)) =ᵐ[volume] fun x => Complex.I * G₁ x) :
    ⟪G,F₁⟫_ℂ + ⟪G₁,F⟫_ℂ = 0 := by
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).flip.comp Complex.conjCLE.toContinuousLinearMap
  have ha : (fun x => B (g x) (fderiv ℝ f x e)) =ᵐ[volume]
      fun x => Complex.I * ⟪G x,F₁ x⟫_ℂ := by
    filter_upwards [hw,hd] with x h₀ h₁
    change fderiv ℝ f x e * conj (g x) = _
    rw [← h₀,h₁,RCLike.inner_apply,mul_assoc]
  have hb : (fun x => B (fderiv ℝ g x e) (f x)) =ᵐ[volume]
      fun x => Complex.I * ⟪G₁ x,F x⟫_ℂ := by
    filter_upwards [hv,hk] with x h₀ h₁
    change f x * conj (fderiv ℝ g x e) = _
    rw [map_neg,neg_eq_iff_eq_neg] at h₁
    rw [← h₀,h₁,map_neg,map_mul,Complex.conj_I,RCLike.inner_apply]
    ring
  have hc : (fun x => B (g x) (f x)) =ᵐ[volume] fun x => ⟪G x,F x⟫_ℂ := by
    filter_upwards [hv,hw] with x h₀ h₁
    rw [h₀,h₁]
    rfl
  have hh := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := volume) (f := g) (g := f) (v := e) (B := B)
    (((L2.integrable_inner G₁ F).const_mul _).congr hb.symm)
    (((L2.integrable_inner G F₁).const_mul _).congr ha.symm)
    ((L2.integrable_inner G F).congr hc.symm) (fun x _ => hg x) (fun x _ => hf x)
  rw [integral_congr_ae ha,integral_congr_ae hb,integral_const_mul,integral_const_mul,
    ← mul_neg] at hh
  rw [L2.inner_def,L2.inner_def]
  exact eq_neg_iff_add_eq_zero.mp (mul_left_cancel₀ Complex.I_ne_zero hh)

end Curvature.Initial.Antipodal
