import Curvature.Extension.Radial.RightInverse.Specialize
import Curvature.Extension.Radial.WeightedConvolution

/-!
# Real convolution with a homogeneous kernel

The real operator of `sc:ce-radial:first-order` has the prescribed
source and output weights. Its representative is the absolutely
convergent convolution almost everywhere.
-/

open Filter MeasureTheory
open scoped ContDiff

noncomputable section

namespace Curvature.Extension.Radial

open Classical

theorem scalarBound : ScalarBound := fun {_ _} => weighted_convolution

variable {d : ℕ} {K : X → ℝ} (hd : d = 1 ∨ d = 2)
    (hK : Homogeneous ((d : ℤ) - 3) K) (h0 : K 0 = 0)
    (hc : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ K x)

def realConvolutionCLM : Z ℝ →L[ℝ] Ordered ℝ d ((d : ℝ) - 5 / 2) :=
  RealGain.operator (scalarBound.gain hd hK h0 hc)

theorem realConvolutionCLM_repr (u : Z ℝ) :
    (realConvolutionCLM hd hK h0 hc u).repr =ᵐ[volume] fun x => ∫ y, K (x - y) * u.repr y :=
  RealGain.operator_repr _ _

include hd hK h0 hc in
theorem realConvolutionCLM_integrable (u : Z ℝ) :
    ∀ᵐ x ∂volume, Integrable (fun y => K (x - y) * u.repr y) :=
  RealGain.integrable (scalarBound.gain hd hK h0 hc) u

end Curvature.Extension.Radial
