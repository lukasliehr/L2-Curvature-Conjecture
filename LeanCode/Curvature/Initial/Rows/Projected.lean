import Curvature.Initial.Rows.Projected.Hessian

/-!
# Differentiating the projected symbol fields

Lemma 62.14 (`st:fd084-1:scalar-rows`). Metric compatibility
differentiates the moving projection. The derivative of the unit
normal is tangent, so the two correction terms use only first
fields of this phase. For the normal symbol derivative in a
tangent direction, Hessian symmetry places that direction in the
projected second slot.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Phase
open Parabolic.Graph (Ambient)

variable {M : Metric} (q : Phase M) {x : Ambient} (hx : x ∈ M.Ω)
include hx

theorem nabla_project {V : Ambient → Ambient} (hV : DifferentiableAt ℝ V x) (W : Ambient) :
    M.nabla (fun y => q.project y (V y)) x W =
      q.project x (M.nabla V x W) -
      M.dot x (M.nabla q.N x W) (V x) • q.N x -
      M.dot x (q.N x) (V x) • M.nabla q.N x W := by
  have hn := q.normal_diff hx
  have hp := ((M.dot_diff hx).clm_apply hn).clm_apply hV
  simp only [q.project_apply]
  rw [M.nabla_sub (W := fun y => M.dot y (q.N y) (V y) • q.N y) hV (hp.smul hn),
    M.nabla_product hp hn,M.vector_compatible hx hn hV,add_smul]
  abel

theorem tan_of_tangent (f : Ambient → ℂ) {v : Ambient} (hv : M.dot x v (q.N x) = 0) :
    q.tan f x v = fderiv ℝ f x v := by
  rw [tan_apply,q.project_fixed hx ((q.mem_plane hx v).mpr hv)]

variable {f : Ambient → ℂ} (hf : ContDiffAt ℝ 2 f x)
include hf

theorem deriv_tan {V : Ambient → Ambient} (hV : DifferentiableAt ℝ V x) (W : Ambient) :
    fderiv ℝ (fun y => q.tan f y (V y)) x W =
      M.complexHessian f x W (q.project x (V x)) +
      q.tan f x (M.nabla V x W) -
      (M.dot x (M.nabla q.N x W) (V x) : ℂ) * q.normal f x -
      (M.dot x (q.N x) (V x) : ℂ) * q.tan f x (M.nabla q.N x W) := by
  have hp : DifferentiableAt ℝ (fun y => q.project y (V y)) x :=
    ((q.project_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt
      (by norm_num)).clm_apply hV
  rw [q.tan_of_tangent hx f (q.normal_tangent hx W)]
  simp only [tan_apply]
  rw [M.complex_hessian_apply hf hp,q.nabla_project hx hV,map_sub,map_sub,map_smul,map_smul,
    Complex.real_smul,Complex.real_smul,normal]
  abel

theorem deriv_normal {W : Ambient} (hW : M.dot x W (q.N x) = 0) :
    fderiv ℝ (q.normal f) x W =
      M.complexHessian f x (q.N x) (q.project x W) +
        q.tan f x (M.nabla q.N x W) := by
  change fderiv ℝ (fun y => fderiv ℝ f y (q.N y)) x W = _
  rw [M.complex_hessian_apply hf (q.normal_diff hx),
    M.complexHessian_symmetric hx hf W (q.N x),q.project_fixed hx ((q.mem_plane hx W).mpr hW),
    q.tan_of_tangent hx f (q.normal_tangent hx W)]

end Curvature.Initial.Double.Phase
