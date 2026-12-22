import Curvature.Initial.DiagonalNormal.Basic

/-!
# Derivative of the unit normal

Lemma `st:initial-dd:normal`.  Each conclusion applies independently
to either phase of the same two-foliation datum.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Phase
open Parabolic.Graph (Ambient)

variable {M : Metric} (p : Phase M) {x : Ambient} (hx : x ∈ M.Ω)
include hx

theorem raise_theta (v : Ambient) :
    M.raise x (p.theta x) v = M.nabla p.N x (p.project x v) := by
  apply (M.invertible hx).injective
  apply ContinuousLinearMap.ext
  intro w
  rw [M.musical hx,theta_apply,p.project_apply x w,map_sub,map_smul,smul_eq_mul,
    p.normal_tangent hx,mul_zero,sub_zero]

theorem nabla_normal (v : Ambient) :
    M.nabla p.N x v = M.raise x (p.theta x) v + M.dot x v (p.N x) • p.alpha x := by
  rw [p.raise_theta hx,p.project_apply,map_sub,map_smul,M.symmetric hx v,alpha,sub_add_cancel]

theorem div_normal : M.div p.N x = M.trace x (p.theta x) := by
  have he : M.nabla p.N x = M.raise x (p.theta x) +
      (M.dot x (p.N x)).smulRight (p.alpha x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [p.nabla_normal hx,add_apply,ContinuousLinearMap.smulRight_apply,M.symmetric hx v]
  have ht : Chart.traceL ((M.dot x (p.N x)).smulRight (p.alpha x)) =
      M.dot x (p.N x) (p.alpha x) :=
    LinearMap.trace_smulRight (M.dot x (p.N x)).toLinearMap _
  rw [M.div_trace,he,map_add,ht,M.symmetric hx (p.N x),p.alpha_tangent hx,add_zero]
  rfl

theorem logA_derivative (v : Ambient) :
    fderiv ℝ p.logA x v = (p.a x)⁻¹ * fderiv ℝ p.a x v := by
  have ha := (p.a_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  have he := (Real.hasDerivAt_log (p.a_pos hx).ne').comp_hasFDerivAt x ha.hasFDerivAt
  change fderiv ℝ (Real.log ∘ p.a) x v = _
  rw [he.fderiv,smul_apply,smul_eq_mul]

theorem alpha_pair {w : Ambient} (hw : w ∈ p.plane x) :
    M.dot x (p.alpha x) w = -fderiv ℝ p.logA x w := by
  have hu : ContDiffAt ℝ 2 p.u x := (p.regular.contDiffAt (M.open_set.mem_nhds hx)).of_le
    (by norm_num)
  have hw' : fderiv ℝ p.u x w = 0 := hw
  have h := p.normal_tangent hx w
  rw [p.normal_pair hx,p.du_normal hx] at h
  rw [alpha,p.normal_pair hx,hw',M.hess_symmetric hx hu,p.logA_derivative hx]
  linarith

theorem grad_split (f : Ambient → ℝ) :
    M.grad f x = p.leafGrad f x + fderiv ℝ f x (p.N x) • p.N x := by
  rw [leafGrad,p.project_apply,M.symmetric hx (p.N x),M.gradient_pair hx,sub_add_cancel]

theorem alpha_eq : p.alpha x = -p.leafGrad p.logA x := by
  apply (M.invertible hx).injective
  apply ContinuousLinearMap.ext
  intro v
  have h := p.alpha_pair hx (p.project_mem hx v)
  rw [p.project_apply,map_sub,map_smul,smul_eq_mul,p.alpha_tangent hx,mul_zero,sub_zero,
    map_sub,map_smul,smul_eq_mul] at h
  rw [h,leafGrad,p.project_apply,map_neg,neg_apply,map_sub,sub_apply,map_smul,smul_apply,
    smul_eq_mul,M.symmetric hx (p.N x) (M.grad p.logA x),M.gradient_pair hx,M.gradient_pair hx,
    mul_comm]

theorem grad_logA :
    M.grad p.logA x = -p.alpha x + fderiv ℝ p.logA x (p.N x) • p.N x := by
  rw [p.grad_split hx,p.alpha_eq hx,neg_neg]

end Curvature.Initial.Double.Phase
