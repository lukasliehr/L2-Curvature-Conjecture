import Curvature.Initial.Double

/-!
# Hessians and the unit normal on the Cartesian chart

For `st:initial-dd:normal`, the ambient connection only needs metric
compatibility and symmetry on the open chart.  Differentiating the
unit constraint and the duality between the normal and the phase
gives the normal derivative in every direction.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)

namespace Metric
variable (M : Metric) {x : Ambient} (hx : x ∈ M.Ω)
include hx

theorem hess_symmetric {f : Ambient → ℝ} (hf : ContDiffAt ℝ 2 f x) (v w : Ambient) :
    M.hess f x v w = M.hess f x w v := by
  change fderiv ℝ (fderiv ℝ f) x v w - fderiv ℝ f x (M.Γ x v w) =
    fderiv ℝ (fderiv ℝ f) x w v - fderiv ℝ f x (M.Γ x w v)
  rw [hf.isSymmSndFDerivAt (by simp) v w,M.torsion hx v w]

theorem complexHessian_symmetric {f : Ambient → ℂ} (hf : ContDiffAt ℝ 2 f x) (v w : Ambient) :
    M.complexHessian f x v w = M.complexHessian f x w v := by
  exact Complex.ext
    (M.hess_symmetric hx (Complex.reCLM.contDiff.comp_contDiffAt x hf) v w)
    (M.hess_symmetric hx (Complex.imCLM.contDiff.comp_contDiffAt x hf) v w)

end Metric

namespace Phase
variable {M : Metric} (p : Phase M) {x : Ambient} (hx : x ∈ M.Ω)
include hx

theorem normal_tangent (v : Ambient) : M.dot x (M.nabla p.N x v) (p.N x) = 0 := by
  have hn := (p.normal_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  have he : (fun y => M.dot y (p.N y) (p.N y)) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [M.open_set.mem_nhds hx] with y hy using p.unit hy
  have h := M.vector_compatible hx hn hn v
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply,M.symmetric hx (p.N x)] at h
  linarith

theorem alpha_tangent : M.dot x (p.alpha x) (p.N x) = 0 :=
  p.normal_tangent hx _

theorem normal_pair (v z : Ambient) :
    M.dot x (M.nabla p.N x v) z =
      fderiv ℝ p.a x v * fderiv ℝ p.u x z + p.a x * M.hess p.u x v z := by
  have hn := (p.normal_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  have ha := (p.a_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  have hu : ContDiffAt ℝ 2 p.u x := (p.regular.contDiffAt (M.open_set.mem_nhds hx)).of_le
    (by norm_num)
  have hc : DifferentiableAt ℝ (fun _ : Ambient => z) x := differentiableAt_const _
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ p.u y z) x :=
    ((hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt one_ne_zero).clm_apply hc
  have hp (y : Ambient) (hy : y ∈ M.Ω) (w : Ambient) :
      M.dot y (p.N y) w = p.a y * fderiv ℝ p.u y w := by
    rw [N,map_smul,smul_apply,smul_eq_mul,M.gradient_pair hy]
  have he : (fun y => M.dot y (p.N y) z) =ᶠ[𝓝 x] fun y => p.a y * fderiv ℝ p.u y z := by
    filter_upwards [M.open_set.mem_nhds hx] with y hy using hp y hy z
  have h := M.vector_compatible hx hn hc v
  rw [he.fderiv_eq,fderiv_fun_mul ha hd,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    hp x hx] at h
  rw [M.hessian_apply hu hc]
  linarith

theorem theta_hessian (v w : Ambient) :
    p.theta x v w = p.a x * M.hess p.u x (p.project x v) (p.project x w) := by
  have he : fderiv ℝ p.u x (p.project x w) = 0 := p.project_mem hx w
  rw [theta_apply,p.normal_pair hx,he,mul_zero,zero_add]

theorem theta_symmetric (v w : Ambient) : p.theta x v w = p.theta x w v := by
  have hu : ContDiffAt ℝ 2 p.u x := (p.regular.contDiffAt (M.open_set.mem_nhds hx)).of_le
    (by norm_num)
  rw [p.theta_hessian hx,p.theta_hessian hx,M.hess_symmetric hx hu]

end Phase
end Curvature.Initial.Double
