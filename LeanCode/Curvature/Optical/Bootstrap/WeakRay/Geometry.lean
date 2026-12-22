import Curvature.Optical.Bootstrap.WeakRay.Geometry.Lists
import Curvature.Optical.Bootstrap.Defect

/-!
# A localized derivative of the weighted squared length

For `st:fd112-2:weak-ray`, expand a coordinate vector in the
parallel frame and pair the gradient with the localized field.
The skew connection term vanishes inside the pairing. Differentiating
the cutoff leaves a product involving the original field alone.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Bootstrap.WeakRay

open Sharp (X Cutoff)
open Sharp.Frame (ListSpace basis)
open Sobolev (Gradient axis)
open Heat (Profiles)
open Massive.FaceTraces.Inputs (grad_eq)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {r : ℕ} {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {θ : X → ℝ} {F : PlaneEvent → ListSpace r} {z : PlaneEvent}

local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)

theorem column_axis (hz : z ∈ Planar.strip s) (a : Fin 2) :
    ∑ i, column A a i z • e i = axis a :=
  (CutTrace.coefficient_axis A.setting hz a).trans (by simp [basis,axis])

theorem test_pair (hz : z ∈ Planar.strip s) (a : Fin 2)
    (g : Gradient 2 (ListSpace r)) (L : X →L[ℝ] ListSpace r)
    (he : ∀ i, ⟪F z,g i⟫_ℝ = ⟪F z,L (e i)⟫_ℝ) :
    ⟪testField A θ F a z,g⟫_ℝ = ⟪θ z.2 • (θ z.2 • F z),L (axis a)⟫_ℝ := by
  rw [PiLp.inner_apply,← column_axis A hz a,map_sum,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [testField_apply,map_smul,real_inner_smul_left,real_inner_smul_right,he]

theorem gradient_pair (θ : X → ℝ) (F : PlaneEvent → ListSpace r) (hz : z ∈ Planar.strip s)
    (a : Fin 2) :
    ⟪testField A θ F a z,Resolvent.gradient A F z⟫_ℝ =
      ⟪θ z.2 • (θ z.2 • F z),
        fderiv ℝ (fun x => A.setting.n (z.1,x) • F (z.1,x)) z.2 (axis a)⟫_ℝ := by
  refine test_pair A hz a _ _ fun i => ?_
  let B := fun j k => A.setting.omega hz.1 i j k z.2
  have hs : ⟪F z,Hodge.Components.action B (F z)⟫_ℝ = 0 := by
    have he := Hodge.Components.action_skew B
      (fun j k => A.setting.omega_skew hz.1 i j k z.2) (F z) (F z)
    rw [real_inner_comm] at he
    linarith only [he]
  rw [Resolvent.gradient,grad_eq A.setting _ hz.1]
  change ⟪F z,_ - Hodge.Components.action B (A.setting.n z • F z)⟫_ℝ = _
  rw [Hodge.Components.action_smul,inner_sub_right,real_inner_smul_right,hs,mul_zero,sub_zero]
  rfl

theorem dn_pair (θ : X → ℝ) (F : PlaneEvent → ListSpace r) (hz : z ∈ Planar.strip s)
    (a : Fin 2) :
    ⟪testField A θ F a z,dnTensor A F z⟫_ℝ =
      ⟪θ z.2 • (θ z.2 • F z),
        fderiv ℝ (fun x => A.setting.n (z.1,x)) z.2 (axis a) • F z⟫_ℝ := by
  let L := fderiv ℝ (fun x => A.setting.n (z.1,x)) z.2
  refine test_pair A hz a _ (L.smulRight (F z)) fun i => ?_
  rw [dnTensor,tensor_apply,Hodge.Setting.list,Defect.one,BroadFace.Chart.dP_apply]
  rfl

private theorem scalar_rule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : X → ℝ} {f : X → E} {x : X} (hn : DifferentiableAt ℝ n x)
    (hθ : DifferentiableAt ℝ θ x) (hf : DifferentiableAt ℝ f x) (v : X) :
    fderiv ℝ (fun y => n y * ‖θ y • f y‖^2) x v =
      2 * ⟪θ x • (θ x • f x),fderiv ℝ (fun y => n y • f y) x v⟫_ℝ -
      ⟪θ x • (θ x • f x),fderiv ℝ n x v • f x⟫_ℝ +
      2 * ⟪θ x • f x,fderiv ℝ θ x v • (n x • f x)⟫_ℝ := by
  have h : DifferentiableAt ℝ (fun y => θ y • f y) x := hθ.smul hf
  rw [fderiv_fun_mul hn (h.norm_sq ℝ),h.hasFDerivAt.norm_sq.fderiv,two_smul,
    fderiv_fun_smul hn hf,fderiv_fun_smul hθ hf]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    ← real_inner_self_eq_norm_sq]
  ring

theorem spatial_derivative (hθ : ContDiff ℝ ∞ θ) (hF : ContDiffOn ℝ ∞ F (Planar.strip s))
    (hz : z ∈ Planar.strip s) (a : Fin 2) :
    fderiv ℝ (fun x => A.setting.n (z.1,x) * ‖θ x • F (z.1,x)‖^2) z.2 (axis a) =
      2 * ⟪testField A θ F a z,Resolvent.gradient A F z⟫_ℝ -
      ⟪testField A θ F a z,dnTensor A F z⟫_ℝ +
      2 * ⟪θ z.2 • F z,fderiv ℝ θ z.2 (axis a) • (A.setting.n z • F z)⟫_ℝ := by
  rw [gradient_pair A θ F hz,dn_pair A θ F hz]
  exact scalar_rule ((CutTrace.smooth_slice A.setting.n_smooth hz.1).differentiable (by simp) _)
    (hθ.differentiable (by simp) _) ((CutTrace.smooth_slice hF hz.1).differentiable (by simp) _) _

end Curvature.Optical.Bootstrap.WeakRay
