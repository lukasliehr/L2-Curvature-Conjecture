import Curvature.Initial.Double.Metric

/-!
# A single regular phase

Definition 62.1(1), `st:initial-dd:setting`. The lapse, vector and
projection are defined on the original Cartesian representative.
The phase is C³ on the open domain and its gradient is nonzero
there. There are no regularity or nonvanishing conditions outside.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)

theorem Metric.hessian_apply (M : Metric) {f : Ambient → ℝ} {W : Ambient → Ambient}
    {x : Ambient} (hf : ContDiffAt ℝ 2 f x) (hW : DifferentiableAt ℝ W x) (v : Ambient) :
    M.hess f x v (W x) =
      fderiv ℝ (fun y => fderiv ℝ f y (W y)) x v - fderiv ℝ f x (M.nabla W x v) := by
  have hd := (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt one_ne_zero
  rw [hess,Chart.scalarHessian,Chart.oneFormD_apply,
    (hd.hasFDerivAt.clm_apply hW.hasFDerivAt).fderiv,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Metric.nabla_apply,map_add]
  unfold Metric.Γ
  ring

structure Phase (M : Metric) where
  u : Ambient → ℝ
  regular : ContDiffOn ℝ 3 u M.Ω
  nonzero : ∀ x ∈ M.Ω, M.grad u x ≠ 0

namespace Phase
variable {M : Metric} (p : Phase M)

def a (x : Ambient) := (M.length x (M.grad p.u x))⁻¹
def N (x : Ambient) := p.a x • M.grad p.u x
def logA (x : Ambient) := Real.log (p.a x)
def project (x : Ambient) : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient - (M.dot x (p.N x)).smulRight (p.N x)
def leafGrad (f : Ambient → ℝ) (x : Ambient) := p.project x (M.grad f x)
def level (c : ℝ) := {x ∈ M.Ω | p.u x = c}
def plane (x : Ambient) : Submodule ℝ Ambient := LinearMap.ker (fderiv ℝ p.u x).toLinearMap

def theta (x : Ambient) : Chart.Form Ambient :=
  (((M.dot x).comp ((M.nabla p.N x).comp (p.project x))).flip.comp (p.project x)).flip

def alpha (x : Ambient) := M.nabla p.N x (p.N x)

theorem theta_apply (x v w : Ambient) :
    p.theta x v w = M.dot x (M.nabla p.N x (p.project x v)) (p.project x w) := rfl

theorem project_apply (x v : Ambient) : p.project x v = v - M.dot x (p.N x) v • p.N x := rfl

theorem grad_regular : ContDiffOn ℝ 2 (M.grad p.u) M.Ω :=
  M.inverse_regular.clm_apply (p.regular.fderiv_of_isOpen M.open_set
    (by norm_num : (2:ℕ∞ω)+1 ≤ 3))

theorem a_regular : ContDiffOn ℝ 2 p.a M.Ω := by
  have hp (x : Ambient) (hx : x ∈ M.Ω) := M.pos hx (p.nonzero x hx)
  exact ((((M.dot_regular.clm_apply p.grad_regular).clm_apply p.grad_regular).sqrt
    (fun x hx => (hp x hx).ne')).inv fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne')

theorem normal_regular : ContDiffOn ℝ 2 p.N M.Ω :=
  p.a_regular.smul p.grad_regular

variable {x : Ambient} (hx : x ∈ M.Ω)
include hx

theorem diff : DifferentiableAt ℝ p.u x :=
  (p.regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)

theorem a_pos : 0 < p.a x :=
  inv_pos.mpr (Real.sqrt_pos.mpr (M.pos hx (p.nonzero x hx)))

theorem unit : M.dot x (p.N x) (p.N x) = 1 := by
  have hp := M.pos hx (p.nonzero x hx)
  have hs : M.length x (M.grad p.u x) ^ 2 = M.dot x (M.grad p.u x) (M.grad p.u x) :=
    Real.sq_sqrt hp.le
  rw [N,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,a,
    ← mul_assoc,← sq,inv_pow,hs,inv_mul_cancel₀ hp.ne']

theorem du (v : Ambient) :
    fderiv ℝ p.u x v = (p.a x)⁻¹ * M.dot x (p.N x) v := by
  rw [N,map_smul,smul_apply,smul_eq_mul,M.gradient_pair hx,inv_mul_cancel_left₀ (p.a_pos hx).ne']

theorem du_normal : fderiv ℝ p.u x (p.N x) = (p.a x)⁻¹ := by
  rw [p.du hx,p.unit hx,mul_one]

theorem du_ne : fderiv ℝ p.u x ≠ 0 := by
  intro he
  have hh := p.du_normal hx
  rw [he,zero_apply] at hh
  exact (inv_ne_zero (p.a_pos hx).ne') hh.symm

theorem mem_plane (v : Ambient) : v ∈ p.plane x ↔ M.dot x v (p.N x) = 0 := by
  change fderiv ℝ p.u x v = 0 ↔ _
  rw [p.du hx,M.symmetric hx (p.N x) v,mul_eq_zero,or_iff_right (inv_ne_zero (p.a_pos hx).ne')]

theorem project_mem (v : Ambient) : p.project x v ∈ p.plane x := by
  rw [p.mem_plane hx,p.project_apply,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    p.unit hx,mul_one,M.symmetric hx v,sub_self]

theorem project_fixed {v : Ambient} (hv : v ∈ p.plane x) : p.project x v = v := by
  rw [p.project_apply,M.symmetric hx (p.N x) v,(p.mem_plane hx v).mp hv,zero_smul,sub_zero]

theorem project_normal : p.project x (p.N x) = 0 := by
  rw [p.project_apply,p.unit hx,one_smul,sub_self]

theorem theta_tangent {v w : Ambient} (hv : v ∈ p.plane x) (hw : w ∈ p.plane x) :
    p.theta x v w = M.dot x (M.nabla p.N x v) w := by
  rw [theta_apply,p.project_fixed hx hv,p.project_fixed hx hw]

theorem theta_normal (v : Ambient) : p.theta x (p.N x) v = 0 ∧ p.theta x v (p.N x) = 0 := by
  simp [theta_apply,p.project_normal hx]

end Phase
end Curvature.Initial.Double
