import Curvature.Initial.ProfileNormalization.Basic
import Curvature.Initial.VerticalTrace.Fourier

/-!
# Projection of a real two-component angular differential

The normalized coefficient in `st:scalar-assembly:selected-packet:words`
uses a genuine complex H¹ class in each angular slot. Compare the
physical energies before returning to the Fourier norm.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius Manifold
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input Word)
open StructuredSymbol (Symbol S1 S3 gradientSize mixedSize)
open CapArea (frame)
open Sobolev (classicalGradient Gradient Hs axis)
open Optical.NormalData (plus)
open AngularChain (d)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
local notation "A" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

open DiagonalCaps (H1real H1complex)
open Bounds.VerticalTrace (real_energy complex_energy weak_gradient)

abbrev AngularArray := EuclideanSpace ℝ (Fin 2)

def component (t : ℝ) (i : Fin 2) : AngularArray →L[ℝ] ℂ :=
  (changeScale t).comp (EuclideanSpace.proj i)

theorem component_bound {t : ℝ} (ht : 0 < t) (i : Fin 2) (v : AngularArray) :
    ‖component t i v‖ ≤ t⁻¹ * ‖v‖ := by
  change ‖changeScale t (v i)‖ ≤ _
  rw [changeScale_norm ht]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (by positivity)

theorem component_gradient {t : ℝ} (ht : 0 < t) (i : Fin 2)
    {f : Space → AngularArray} (hs : ContDiff ℝ 1 f) (x : Space) :
    ‖classicalGradient (component t i ∘ f) x‖ ≤ t⁻¹ * ‖classicalGradient f x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hd := (hs.differentiable one_ne_zero x).hasFDerivAt
  have he : classicalGradient (component t i ∘ f) x j = component t i (classicalGradient f x j) :=
    DFunLike.congr_fun ((component t i).hasFDerivAt.comp x hd).fderiv (axis j)
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (component_bound ht i _) _

theorem project_energy {t : ℝ} (ht : 0 < t) (i : Fin 2)
    {f : Space → AngularArray} (hs : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    H1complex (component t i ∘ f) ≤ ENNReal.ofReal t⁻¹ * H1real f := by
  have h₁ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume)
    (f := component t i ∘ f) (g := f) (.of_forall fun x => component_bound ht i (f x)) 2
  have h₂ := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume)
    (f := classicalGradient (component t i ∘ f)) (g := classicalGradient f)
    (.of_forall (component_gradient ht i hs)) 2
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [complex_energy ((component t i).contDiff.comp hs) (hk.comp_left (map_zero _)),
    mul_pow,real_energy hs hk,mul_add,← mul_pow,← mul_pow]
  exact add_le_add (ENNReal.pow_le_pow_left h₁) (ENNReal.pow_le_pow_left h₂)

theorem complex_class {g : Space → ℂ} (hs : ContDiff ℝ 1 g) (hk : HasCompactSupport g) :
    ∃ u : Hs 1 3 ℂ, ⇑(Hs.physical zero_le_one u) =ᵐ[volume] g ∧ ‖u‖ₑ = H1complex g := by
  classical
  have hf := hs.continuous.memLp_of_hasCompactSupport hk (p := 2) (μ := volume)
  obtain ⟨G,hG,_⟩ := Sobolev.weak_gradient_components (weak_gradient hs hk)
  obtain ⟨u,hu⟩ := (Fourier.Normalization.radial_iff_one (hf.toLp g)).mp
    ((Fourier.Normalization.radial_iff_partials _).mpr fun j => ⟨G j,hG j⟩)
  refine ⟨u,by rw [hu]; exact hf.coeFn_toLp,?_⟩
  have he : H1complex g ^ 2 = ‖u‖ₑ ^ 2 := by
    rw [H1complex,dif_pos hf,← hu,Bounds.Hx_sq,Fourier.Normalization.weighted_norm]
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp he.ge)
    ((ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp he.le)

namespace BoundsBeforeNormalization
variable {P : Parameters} {ε C : ℝ} {D : Input P ε} {W : Word}
    (h : BoundsBeforeNormalization D W C)

include h

theorem slot_eq (w : Sphere) (i : Fin 2) :
    h.symbol.dr w (frame w i) = component (W.V ε) i ∘ dr D W w :=
  funext (h.symbol_dr w i)

theorem slot_class (w : Sphere) (i : Fin 2) :
    ∃ u : Hs 1 3 ℂ, ⇑(Hs.physical zero_le_one u) =ᵐ[volume] h.symbol.dr w (frame w i) ∧
      ‖u‖ ≤ C * ε / W.V ε := by
  rw [h.slot_eq]
  have hs : ContDiff ℝ 1 (dr D W w) := (h.dr_regular w).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)
  have hk := PacketSobolev.supported (h.dr_off w)
  obtain ⟨u,hu,he⟩ := complex_class ((component (W.V ε) i).contDiff.comp hs)
    (hk.comp_left (map_zero _))
  refine ⟨u,hu,?_⟩
  have hv := posV D W
  have hc := zero_lt_one.trans_le h.one
  have hp := D.small.1
  rw [div_eq_inv_mul,← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_norm,he,
    ENNReal.ofReal_mul (by positivity)]
  exact (project_energy hv i hs hk).trans (mul_le_mul_right (h.mixed w) _)

end BoundsBeforeNormalization
end Curvature.Initial.SmoothProfile
