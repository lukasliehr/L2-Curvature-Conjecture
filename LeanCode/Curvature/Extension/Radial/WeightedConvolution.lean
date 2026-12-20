import Curvature.Extension.Radial.WeightedDerivative
import Curvature.Extension.Radial.Gain

/-!
# Weighted gain for a scalar complex homogeneous convolution

`sc:ce-radial:first-order`, scalar complex case. The same constant
controls every multi-index. The companion module `ArrayConvolution`
treats finite arrays, linearity on classes and translations.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

noncomputable section

namespace Curvature.Extension.Radial

open Sobolev
open Curvature.Extension.Classical (p p_pos p_continuous)

theorem weighted_convolution {d : ℕ} {K : X → ℂ}
    (hd : d=1 ∨ d=2) (hK : Homogeneous ((d : ℤ)-3) K)
    (h0 : K 0 = 0) (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x) :
    WeightedGain d K := by
  let I := {γ : MultiIndex 3 // γ ∈ indices 3 d}
  choose C hC h using fun γ : I => weighted_derivative hd hK h0 hc (mem_indices.mp γ.2)
  refine ⟨∑ a : I, C a, Finset.sum_nonneg fun a _ => hC a, fun {f} hf =>
    ⟨(absolute_convolution hd hK h0 hc hf).1, fun γ hγ => ?_⟩⟩
  let a : I := ⟨γ, mem_indices.mpr hγ⟩
  have ha : C a ≤ ∑ b : I, C b :=
    Finset.single_le_sum (f := C) (fun b _ => hC b) (Finset.mem_univ _)
  obtain ⟨g, hw, hm, hb, hl, ht⟩ := h a hf
  simp_rw [← gainWeight_rpow hγ]
  exact ⟨g, hw, hm, hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _), hl,
    fun h' => (ht h').trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ha) _)⟩

end Curvature.Extension.Radial
