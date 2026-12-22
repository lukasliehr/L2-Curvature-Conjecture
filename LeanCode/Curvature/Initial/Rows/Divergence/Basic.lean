import Curvature.Initial.Rows.Basic
import Curvature.Initial.ScaledDirections.Regularity

/-!
# Scalar coefficients in the two scaled divergences

In `st:fd084-1:symbol-rows`, the first divergence has real
coefficient J and one directional derivative of the amplitude.
The second acts on G and accounts for both lapse factors.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows.Input
open Parabolic.Graph (Ambient)
open Double (multiple)
open Side (left right)

variable (a : Input) {x : Ambient}

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


def J (x : Ambient) : ℝ :=
  a.M.div (a.D.U₁ a.d) x + fderiv ℝ a.D.second.logA x (a.D.U₁ a.d x) -
    (a.D.H a.d x)⁻¹ * fderiv ℝ (a.D.H a.d) x (a.D.U₁ a.d x)

def K (x : Ambient) : ℝ :=
  a.M.div (a.D.U₂ a.d) x + fderiv ℝ a.D.first.logA x (a.D.U₂ a.d x) +
    fderiv ℝ a.D.second.logA x (a.D.U₂ a.d x) -
    2 * (a.D.H a.d x)⁻¹ * fderiv ℝ (a.D.H a.d) x (a.D.U₂ a.d x)

def G (x : Ambient) : ℂ :=
  (a.J x : ℂ) * a.amplitude x + fderiv ℝ a.amplitude x (a.D.U₁ a.d x)

theorem amplitude_regular : ContDiffOn ℝ 2 a.amplitude a.M.Ω :=
  (a.regular left).mul (a.regular right)

theorem amplitude_diff (hx : x ∈ a.D.U) : DifferentiableAt ℝ a.amplitude x :=
  (a.amplitude_regular.contDiffAt (a.M.open_set.mem_nhds hx.1)).differentiableAt (by norm_num)

end Curvature.Initial.Rows.Input
