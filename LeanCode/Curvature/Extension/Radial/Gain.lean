import Curvature.Extension.Classical.Weight
import Curvature.Extension.Radial.Convolution
import Curvature.Sobolev.HomogeneousConvolution.LowerKernel

/-!
# Scalar form of the weighted convolution estimate

The complex estimate in `sc:ce-radial:first-order`. The bound is uniform
over all admissible inputs and all multi-indices up to the gain. The two
cases of derivative order carry different additional conclusions.
-/

open Filter MeasureTheory
open scoped ENNReal

namespace Curvature.Extension.Radial

open Sobolev
open Curvature.Extension.Classical (p)

/-- The weighted convolution conclusion for a single complex kernel. -/
def WeightedGain (d : ℕ) (K : X → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → ℂ}, MemLp (fun x => p x • f x) 2 →
    (∀ᵐ x ∂volume, Integrable (fun y => K (x-y) * f y)) ∧
    ∀ γ : MultiIndex 3, (∑ j, γ j) ≤ d → ∃ g : X → ℂ,
      HasWeakPartial ⊤ γ (convolve K f) g ∧
      MemLp (fun x => (p x ^ (1 - (d : ℝ) + (∑ j, γ j : ℕ))) • g x) 2 ∧
      eLpNorm (fun x => (p x ^ (1 - (d : ℝ) + (∑ j, γ j : ℕ))) • g x) 2 volume ≤
        ENNReal.ofReal C * eLpNorm (fun x => p x • f x) 2 volume ∧
      ((∑ j, γ j) < d → (∀ᵐ x ∂volume, Integrable (fun y => lowerKernel γ K (x-y) * f y)) ∧
        g =ᵐ[volume] convolve (lowerKernel γ K) f) ∧
      ((∑ j, γ j) = d → eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume)

end Curvature.Extension.Radial
