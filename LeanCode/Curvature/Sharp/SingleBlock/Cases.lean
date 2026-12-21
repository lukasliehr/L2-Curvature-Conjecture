import Curvature.Sharp.SingleBlock.Duality
import Curvature.Sharp.SingleBlock.Representatives

/-!
# The two frequency orders in the integrated estimate

The input has a time variable and the test does not. Place the
antiderivative on whichever factor has the higher spatial frequency.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Sharp.SingleBlock
open Sobolev (L2Class axis classicalGradient)

variable {T : ℝ} {N j k : ℕ} (a : Multiplier T) {u : SlabL2 T} {w : L2Class 2 ℂ}
    (hu : SlabLocalized T N j u) (hw : Localized N k w)

private theorem inverse_bound (N k : ℕ) (w : L2Class 2 ℂ) :
    ‖inverseDeriv N k w‖ₑ ≤ ENNReal.ofReal (kernelConstant N) * ‖w‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (kernelConstant_pos N).le]
  exact ENNReal.ofReal_le_ofReal ((inverseDeriv N k).le_of_opNorm_le (norm_inverseDeriv N k) w)

private theorem fixed_inverse (hw : Localized N k w) (hk : 0 < k) :
    AntiDiv T (scale k) (fixed w) (fixed (inverseDeriv N k w)) := by
  have hh := localized_inverseDeriv N k w
  refine .of_forall fun _ => ⟨_,hh.rep_smooth,hh.rep_ae.symm,?_⟩
  filter_upwards [hw.rep_ae] with x hx
  rw [hw.divergence hk,hx]
  rfl

private theorem fixed_gradient (hw : Localized N k w) :
    Low T (fixed w) (fixed (classicalGradient (rep w))) :=
  .of_forall fun _ => ⟨_,hw.rep_smooth,hw.rep_ae.symm,.rfl⟩

private theorem grad_mem (hw : Localized N k w) :
    MemLp (classicalGradient (rep w)) 2 volume :=
  (Lp.memLp (bandGradient N k ℂ w)).ae_eq hw.gradient_ae.symm

include hu hw

theorem slab_high (hj : 0 < j) (t : ℝ) :
    ENNReal.ofReal (scale j) * ‖form T t a.val u (fixed w)‖ₑ ≤
      ENNReal.ofReal (kernelConstant N * scale k) * ENNReal.ofReal (kernelConstant N) *
        a.M * ‖u‖ₑ * ‖w‖ₑ := by
  obtain ⟨W,hW,hb,hdiv⟩ := high_rep (Lp.memLp u) hu hj
  have hK := (mul_pos (kernelConstant_pos N) (scale_pos k)).le
  have hsup : ∀ᵐ x ∂volume, ‖w x‖ ≤ kernelConstant N * scale k * ‖w‖ := by
    filter_upwards [hw.rep_ae] with x hx
    rw [← hx]
    exact hw.rep_bound x
  have h₁ := triple_Q a.property.measurable a.property.finite hW (Lp.memLp w)
  have he := product_fixed_low hW (Lp.memLp w) hsup
  have h₂ := triple_gradient a.property.gradient hW (Lp.memLp w)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW.2) he
  have h₃ := triple_Q a.property.measurable a.property.finite hW (grad_mem hw)
  have hi := product_integrable a.property (Lp.memLp u) (Lp.memLp w)
  have hz := integrated (scale_pos j).le a.property hdiv (fixed_gradient hw) hi
    h₁.1 h₂.1 h₃.1 t
  rw [← Lp.enorm_def] at hb
  have he₂ := h₂.2.trans (mul_le_mul_right (mul_le_mul_right hb _) _)
  have he₃ := h₃.2.trans (mul_le_mul' (mul_le_mul_right hb _) hw.gradient_bound)
  refine hz.trans ((add_le_add he₂ he₃).trans_eq ?_)
  rw [Multiplier.M,← Lp.enorm_def,ENNReal.ofReal_mul hK,ofReal_norm]
  ring

theorem fixed_high (hk : 0 < k) (t : ℝ) :
    ENNReal.ofReal (scale k) * ‖form T t a.val u (fixed w)‖ₑ ≤
      ENNReal.ofReal (kernelConstant N * scale j) * ENNReal.ofReal (kernelConstant N) *
        a.M * ‖u‖ₑ * ‖w‖ₑ := by
  obtain ⟨b,D,hb,hbn,hD,hbound,hrep⟩ := low_rep (Lp.memLp u) hu
  let V := inverseDeriv N k w
  have hL : Low T u D := by
    filter_upwards [hrep] with s hs
    obtain ⟨L,h₁,h₂,h₃,_⟩ := hs
    exact ⟨L,h₁,h₂,h₃⟩
  have hsup : ∀ᵐ s ∂time T, ∀ᵐ x ∂volume, ‖u (s,x)‖ ≤ kernelConstant N * scale j * b s := by
    filter_upwards [hrep] with s hs
    obtain ⟨L,_,he,_,hl⟩ := hs
    filter_upwards [he] with x hx
    exact (congrArg norm hx).trans_le (hl x)
  have h₁ := triple_Q a.property.measurable a.property.finite (Lp.memLp u) (Lp.memLp V)
  have he := product_slab_low (Lp.memLp u) (Lp.memLp V)
    (mul_pos (kernelConstant_pos N) (scale_pos j)).le hb hsup
  have h₂ := triple_gradient a.property.gradient (Lp.memLp u) (Lp.memLp V)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.2) (Lp.memLp V).2) he
  have h₃ := triple_Q a.property.measurable a.property.finite hD (Lp.memLp V)
  have hi := product_integrable a.property (Lp.memLp u) (Lp.memLp w)
  rw [triple_swap] at h₁ h₂ h₃
  rw [product_swap] at hi
  rw [form_swap]
  have hz := integrated (scale_pos k).le a.property (fixed_inverse hw hk) hL hi
    h₁.1 h₂.1 h₃.1 t
  have hv : eLpNorm V 2 volume ≤ ENNReal.ofReal (kernelConstant N) * ‖w‖ₑ := by
    rw [← Lp.enorm_def]
    exact inverse_bound N k w
  have he₂ := h₂.2.trans (mul_le_mul_right (mul_le_mul_right hv _) _)
  have he₃ := h₃.2.trans (mul_le_mul' (mul_le_mul_right hbound _) hv)
  refine hz.trans ((add_le_add he₂ he₃).trans_eq ?_)
  rw [Multiplier.M,hbn,← Lp.enorm_def,← Lp.enorm_def]
  ring

end Curvature.Sharp.SingleBlock
