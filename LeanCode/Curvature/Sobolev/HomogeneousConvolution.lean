import Curvature.Sobolev.HomogeneousConvolution.Plancherel
import Curvature.Sobolev.HomogeneousConvolution.Lower

/-!
# The unweighted top-order bound for homogeneous convolution

The Fourier part of `sc:ce-radial:first-order`, for scalar complex entries
of a kernel and bounded-support L² data. The constant is uniform in the
input, its support radius and the top-order multi-index.
-/

noncomputable section

open MeasureTheory Filter FourierTransform
open scoped ENNReal ContDiff Topology

namespace Curvature.Extension.Radial

open Sobolev Dyadic

theorem homogeneous_top_derivatives {d : ℕ} {K : X → ℂ}
    (hd : d = 1 ∨ d = 2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : MultiIndex 3, (∑ j, γ j) = d →
      ∀ f : X → ℂ, MemLp f 2 → (∃ L : ℝ, ∀ᵐ x, L ≤ ‖x‖ → f x = 0) →
      ∃ g : X → ℂ, HasWeakPartial ⊤ γ (convolve K f) g ∧ MemLp g 2 ∧
        eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
  obtain ⟨C,hC,h⟩ := multiplier_limit hK h0 hc (by omega)
  refine ⟨C,hC,fun γ hγ f hf hs ↦ ?_⟩
  obtain ⟨m,hm,ht,hB,hb⟩ := h γ hγ
  obtain ⟨L,hL⟩ := hs
  have hi := bounded_input_integrable hf hL
  have hu := integral_fourier_memLp hf hi
  let G := fun n ↦ ⇑(𝓕⁻ ((multiplier_mem hu (multiplier_measurable hc γ n) (hB n)).toLp _)
    : L2Class 3 ℂ)
  have he (N : ℕ) : HasWeakPartial ⊤ γ (convolve (trunc K N) f) (G N) :=
    convolution_derivative hf hi (trunc_integrable hc N) γ (fun _ ↦ rfl)
      (multiplier_mem hu (multiplier_measurable hc γ N) (hB N))
  have hg := inverse_product_limit hu hC (multiplier_measurable hc γ) hm ht hB hb
  have hh := local_convolution hd hK h0 hc hf hL
  exact ⟨_, HasWeakDeriv.closed he hh hg, Lp.memLp _,
    (inverse_product_norm hu hm hb).trans_eq (congrArg (ENNReal.ofReal C * ·)
      (integral_fourier_norm hf hi))⟩

end Curvature.Extension.Radial
