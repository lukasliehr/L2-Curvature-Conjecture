import Curvature.Initial.ShellOuter.Basic
import Curvature.Initial.SelectedCartesian.Sphere
import Curvature.Initial.ScaledDirections.Vectors

/-!
# Identifying the exterior lapse, normal and projected second form

Differentiate the normalized gradient and test against the projected
second slot. Its pairing with the unnormalized gradient vanishes, so
the derivative of the scaling factor contributes zero.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold ENNReal
noncomputable section

namespace Curvature.Initial.ShellOuter
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane)
open Inversion (Seed)
open CapArea (Frame frame)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)
open Cap.Outer (Phase Chosen Result actual V F band region)
open Sobolev (directional classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {A : Setup c} {p : Parameters A} {D C η : ℝ}
    {g k : Field} {u : Seed} {w : Sphere}

open Cap.Outer (restriction lapse normal theta reference)
open SelectedCartesian (da dN dTheta)

theorem hess (M : Double.Metric) (p : Double.Phase M) {x : Ambient} (hx : x ∈ M.Ω)
    (v z : Ambient) :
    M.hess p.u x v z = M.dot x (M.nabla (M.grad p.u) x v) z := by
  have hh := (p.grad_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  have he := M.vector_compatible hx hh (differentiableAt_const z) v
  have ha : (fun y => M.dot y (M.grad p.u y) z) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ p.u y z) :=
    (M.open_set.eventually_mem hx).mono fun y hy => M.gradient_pair hy p.u z
  rw [ha.fderiv_eq,M.gradient_pair hx] at he
  rw [M.hessian_apply (W := fun _ => z)
    ((p.regular.contDiffAt (M.open_set.mem_nhds hx)).of_le (by norm_num))
      (differentiableAt_const z),he,add_sub_cancel_right]

theorem projected (M : Double.Metric) (p : Double.Phase M) {x : Ambient} (hx : x ∈ M.Ω)
    (v z : Ambient) :
    p.theta x v z = p.a x * M.hess p.u x (p.project x v) (p.project x z) := by
  have hg := (p.grad_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  have ha := (p.a_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  have hh : M.dot x (M.grad p.u x) (p.project x z) = 0 :=
    (M.gradient_pair hx _ _).trans (p.project_mem hx z)
  rw [p.theta_apply,hess M p hx,show p.N = (fun y => p.a y • M.grad p.u y) from rfl,M.nabla_product ha hg,
    map_add,add_apply,map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    hh,mul_zero,zero_add]

namespace Control
variable {r : Bounds.Regular g u} (h : Control r k C η)
include h

theorem a_eq : restriction (actual g k u) Cap.Outer.lapse = fun z => r.a z.2 z.1 := by
  obtain ⟨_,q⟩ := h.phase
  exact funext fun z => q.a_eq r k z.1 z.2

theorem N_eq (j : Fin 3) : restriction (actual g k u) (Cap.Outer.normal j) =
    fun z => r.N z.2 z.1 j := by
  obtain ⟨_,q⟩ := h.phase
  exact funext fun z => congrArg (fun v : Ambient => v j) (q.Y_eq r k z.1 z.2)

theorem theta_eq (i j : Fin 3) :
    restriction (actual g k u) (theta i j) = fun z => r.theta z.2 z.1 (axis i) (axis j) := by
  obtain ⟨_,q⟩ := h.phase
  exact funext fun z => (q.theta_eq r k z.1 z.2 i j).trans
    (projected r.cartesian (r.phase z.2) (mem_univ z.1) (axis i) (axis j)).symm

theorem lapse_error : restriction (actual g k u) Cap.Outer.lapse - restriction (reference 1) Cap.Outer.lapse =
    fun z => r.a z.2 z.1 - 1 := by
  ext z
  rw [Pi.sub_apply,h.a_eq,Cap.Outer.reference_lapse]

theorem normal_error (j : Fin 3) :
    restriction (actual g k u) (Cap.Outer.normal j) - restriction (reference 1) (Cap.Outer.normal j) =
      fun z => (r.N z.2 z.1 - z.2.val) j := by
  ext z
  rw [Pi.sub_apply,h.N_eq,Cap.Outer.reference_normal]
  rfl

end Control

end Curvature.Initial.ShellOuter
