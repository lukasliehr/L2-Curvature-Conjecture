import Curvature.Initial.ScaledDirections.Regularity

/-!
# Scalar derivatives at positive separation

Lemma 62.14 (`st:fd084-1:scalar-rows`). Metric compatibility
differentiates the squared length formula for S without any
derivative of a Cartesian coefficient. The reciprocal is taken
only on the open set where the two phases are transverse.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Data
open Parabolic.Graph (Ambient)

variable {M : Metric} (D : Data M) {d : ℝ} {x : Ambient} (hd : 0 < d) (hx : x ∈ D.U)
include hd hx

theorem deriv_S (v : Ambient) :
    fderiv ℝ (D.S d) x v = M.dot x (D.R d x) (M.nabla (D.R d) x v) := by
  have he : D.S d =ᶠ[𝓝 x] fun y => (2:ℝ)⁻¹ * M.dot y (D.R d y) (D.R d y) := by
    filter_upwards [D.open_U.mem_nhds hx] with y hy
    rw [D.S_pair hd hy,div_eq_inv_mul]
  have hr := D.R_diff d hx
  have hp := ((M.dot_diff hx.1).clm_apply hr).clm_apply hr
  rw [he.fderiv_eq (𝕜 := ℝ),(hp.hasFDerivAt.const_mul (2:ℝ)⁻¹).fderiv,
    smul_apply,smul_eq_mul,M.vector_compatible hx.1 hr hr,
    M.symmetric hx.1 (M.nabla (D.R d) x v)]
  ring

theorem deriv_s (v : Ambient) :
    fderiv ℝ D.s x v = -(d^2 * fderiv ℝ (D.S d) x v) := by
  rw [funext (D.s_eq hd),fderiv_const_sub,((D.S_diff d hx).hasFDerivAt.const_mul (d^2)).fderiv,
    neg_apply,smul_apply,smul_eq_mul]

omit hd hx in
theorem deriv_H (_hd : 0 < d) (hx : x ∈ D.U) (v : Ambient) :
    fderiv ℝ (D.H d) x v =
      (1 + D.s x) * fderiv ℝ (D.S d) x v + D.S d x * fderiv ℝ D.s x v := by
  have hp : DifferentiableAt ℝ (fun y => 1 + D.s y) x := (D.s_diff hx).const_add 1
  rw [funext (D.H_eq d),fderiv_fun_mul (D.S_diff d hx) hp,fderiv_const_add,add_apply,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  ring

theorem deriv_H_inv (v : Ambient) :
    fderiv ℝ (fun y => (D.H d y)⁻¹) x v =
      -((D.H d x)⁻¹ ^ 2) * fderiv ℝ (D.H d) x v := by
  have hp := (hasDerivAt_inv (D.H_pos hd hx).ne').comp_hasFDerivAt x (D.H_diff d hx).hasFDerivAt
  change fderiv ℝ ((fun r : ℝ => r⁻¹) ∘ D.H d) x v = _
  rw [hp.fderiv,smul_apply,smul_eq_mul,inv_pow]

end Curvature.Initial.Double.Data
