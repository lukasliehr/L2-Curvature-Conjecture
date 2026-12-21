import Curvature.Sharp.SingleBlock.Products
import Curvature.Sharp.SingleBlock.Parts

/-!
# Integrating the good-slice inequalities

Keep the spatial representatives in each slice separate from the
jointly measurable fields. Only integrals of the latter occur in
the time integration, including for a zero-length prefix.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Sharp.SingleBlock

open Sobolev (axis classicalGradient HasWeakGradient)

variable {T d : ℝ} {v H L : ℝ × X → ℂ} {g W D : ℝ × X → PlaneGradient}

def AntiDiv (T d : ℝ) (H : ℝ × X → ℂ) (W : ℝ × X → PlaneGradient) : Prop :=
  ∀ᵐ t ∂time T, ∃ V : X → PlaneGradient, ContDiff ℝ ∞ V ∧
    (fun x => W (t,x)) =ᵐ[volume] V ∧
    ∀ᵐ x ∂volume, (∑ i : Fin 2, fderiv ℝ V x (axis i) i) = (d:ℂ) * H (t,x)

def Low (T : ℝ) (L : ℝ × X → ℂ) (D : ℝ × X → PlaneGradient) : Prop :=
  ∀ᵐ t ∂time T, ∃ w : X → ℂ, ContDiff ℝ ∞ w ∧
    (fun x => L (t,x)) =ᵐ[volume] w ∧ (fun x => D (t,x)) =ᵐ[volume] classicalGradient w

def product (v H L : ℝ × X → ℂ) (z : ℝ × X) := v z * H z * L z

theorem product_swap (v H L : ℝ × X → ℂ) : product v H L = product v L H :=
  funext fun _ => mul_right_comm _ _ _

def form (T t : ℝ) (v H L : ℝ × X → ℂ) :=
  ∫ s in Icc 0 t, ∫ x, product v H L (s,x) ∂volume ∂time T

theorem form_swap (T t : ℝ) (v H L : ℝ × X → ℂ) :
    form T t v H L = form T t v L H := by rw [form,form,product_swap v H L]

theorem slice_estimate (hd : 0 ≤ d) (hv : HasM T v g) (hw : AntiDiv T d H W) (hl : Low T L D)
    (hi : Integrable (product v H L) (slab T))
    (h₁ : Integrable (triple v W L) (slab T))
    (h₂ : Integrable (triple g W L) (slab T))
    (h₃ : Integrable (triple v W D) (slab T)) :
    ∀ᵐ s ∂time T, d * ‖∫ x, product v H L (s,x)‖ ≤
      (∫ x, triple g W L (s,x)) + (∫ x, triple v W D (s,x)) := by
  filter_upwards [hv.weak,hw,hl,hi.prod_right_ae,h₁.prod_right_ae,h₂.prod_right_ae,
    h₃.prod_right_ae] with s hweak hW hL hI hV hG hD
  obtain ⟨V,hV',he,hdiv⟩ := hW
  obtain ⟨w,hw',he',hd'⟩ := hL
  have e₀ : (fun x => product v H L (s,x)) =ᵐ[volume]
      (fun x => v (s,x) * H (s,x) * w x) := by
    filter_upwards [he'] with x hx
    rw [product,hx]
  have e₁ : (fun x => triple v W L (s,x)) =ᵐ[volume]
      (fun x => ‖v (s,x)‖ * ‖V x‖ * ‖w x‖) := by
    filter_upwards [he,he'] with x hx hx'
    rw [triple,hx,hx']
  have e₂ : (fun x => triple g W L (s,x)) =ᵐ[volume]
      (fun x => ‖g (s,x)‖ * ‖V x‖ * ‖w x‖) := by
    filter_upwards [he,he'] with x hx hx'
    rw [triple,hx,hx']
  have e₃ : (fun x => triple v W D (s,x)) =ᵐ[volume]
      (fun x => ‖v (s,x)‖ * ‖V x‖ * ‖classicalGradient w x‖) := by
    filter_upwards [he,hd'] with x hx hx'
    rw [triple,hx,hx']
  rw [integral_congr_ae e₀,integral_congr_ae e₂,integral_congr_ae e₃]
  exact slice_parts (H := fun x => H (s,x)) hd hweak.2 hV' hw' hdiv
    (hI.congr e₀) (hV.congr e₁) (hG.congr e₂) (hD.congr e₃)

theorem integrated (hd : 0 ≤ d) (hv : HasM T v g) (hw : AntiDiv T d H W) (hl : Low T L D)
    (hi : Integrable (product v H L) (slab T))
    (h₁ : Integrable (triple v W L) (slab T))
    (h₂ : Integrable (triple g W L) (slab T))
    (h₃ : Integrable (triple v W D) (slab T)) (t : ℝ) :
    ENNReal.ofReal d * ‖form T t v H L‖ₑ ≤
      eLpNorm (triple g W L) 1 (slab T) + eLpNorm (triple v W D) 1 (slab T) := by
  have h := slice_estimate hd hv hw hl hi h₁ h₂ h₃
  have hbound : d * ‖form T t v H L‖ ≤
      (∫ z, triple g W L z ∂slab T) + (∫ z, triple v W D z ∂slab T) := by
    have hu := integral_mono_ae (hi.integral_prod_left.norm.const_mul d)
      (h₂.integral_prod_left.add h₃.integral_prod_left) h
    simp only [Pi.add_apply,integral_const_mul,
      integral_add h₂.integral_prod_left h₃.integral_prod_left] at hu
    rw [slab,integral_prod _ h₂,integral_prod _ h₃]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hd) hu
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hi.integral_prod_left.norm (.of_forall fun _ => norm_nonneg _))
  rw [← ofReal_norm,← ENNReal.ofReal_mul hd]
  refine (ENNReal.ofReal_le_ofReal hbound).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_one_eq_lintegral_enorm,
    ofReal_integral_eq_lintegral_ofReal h₂ (.of_forall fun _ => triple_nonneg ..),
    ofReal_integral_eq_lintegral_ofReal h₃ (.of_forall fun _ => triple_nonneg ..)]
  exact add_le_add (lintegral_mono fun _ => (Real.enorm_of_nonneg (triple_nonneg ..)).symm.le)
    (lintegral_mono fun _ => (Real.enorm_of_nonneg (triple_nonneg ..)).symm.le)

end Curvature.Sharp.SingleBlock
