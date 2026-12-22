import Curvature.Initial.Rows.Divergence.Factors

/-!
# The two divergences in the coefficient row expansion

For `st:fd084-1:symbol-rows`, differentiate the first divergence
only on the open set where the scaled angle is positive. Both
lapses and both powers of the angular denominator contribute to K.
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


theorem first_divergence (hx : x ∈ a.D.U) :
    a.D.adjoint₁ a.amplitude x = (a.factor a.D.second x : ℂ) * a.G x := by
  have hU := a.D.U₁_diff a.d hx
  have h := a.factor_diff a.D.second hx
  rw [Double.Data.adjoint₁,a.A₁_eq,a.M.complex_product (V := fun y => a.factor a.D.second y • a.D.U₁ a.d y) (a.amplitude_diff hx) (h.smul hU),
    a.M.divergence_product h hU,map_smul,a.factor_deriv a.D.second hx,G,J,Complex.real_smul]
  push_cast
  ring

theorem first_divergence_diff (hx : x ∈ a.D.U) :
    DifferentiableAt ℝ (a.D.adjoint₁ a.amplitude) x :=
  ((a.D.adjoint_regular (by norm_num : (1:ℕ∞ω)+1 ≤ 2) a.D.A₁_regular
    (a.amplitude_regular.mono a.D.U_subset)).contDiffAt (a.D.open_U.mem_nhds hx)).differentiableAt
      one_ne_zero

theorem first_deriv (hx : x ∈ a.D.U) (v : Ambient) :
    fderiv ℝ (a.D.adjoint₁ a.amplitude) x v =
      (a.factor a.D.second x : ℂ) * fderiv ℝ a.G x v +
      a.G x * (fderiv ℝ (a.factor a.D.second) x v : ℂ) := by
  have he : a.D.adjoint₁ a.amplitude =ᶠ[𝓝 x]
      fun y => (Complex.ofRealCLM ∘ a.factor a.D.second) y * a.G y :=
    (a.D.open_U.eventually_mem hx).mono fun _ hy => a.first_divergence hy
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x (a.factor_diff a.D.second hx).hasFDerivAt
  rw [he.fderiv_eq,fderiv_fun_mul hd.differentiableAt (a.G_diff hx),hd.fderiv,add_apply,
    smul_apply,smul_apply]
  rfl

theorem divergence_eq (hx : x ∈ a.D.U) :
    a.divergence x = a.prefactor x * ((a.D.H a.d x)⁻¹ : ℝ)^2 *
      (fderiv ℝ a.G x (a.D.U₂ a.d x) + (a.K x : ℂ) * a.G x) := by
  have hU := a.D.U₂_diff a.d hx
  have h := a.factor_diff a.D.first hx
  rw [divergence,Double.Data.adjoint₂,a.A₂_eq,
    a.M.complex_product (V := fun y => a.factor a.D.first y • a.D.U₂ a.d y) (a.first_divergence_diff hx) (h.smul hU),
    a.M.divergence_product h hU,map_smul,a.first_deriv hx,a.first_divergence hx,
    a.factor_deriv a.D.first hx,a.factor_deriv a.D.second hx,Complex.real_smul,K,prefactor,
    factor,factor]
  push_cast
  ring

end Curvature.Initial.Rows.Input
