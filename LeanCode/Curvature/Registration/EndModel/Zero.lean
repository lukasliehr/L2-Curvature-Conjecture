import Curvature.Registration.EndModel.Reference

/-!
# Fundamental forms of the zero level

For `st:fd217-1:registration`, the future unit normal is the time
axis on the entire zero level. Its tangential derivative vanishes
there, as do the tangential derivatives of the time row. Lowering
the Christoffel symbol therefore leaves minus one half of the
spatial velocity for the second form.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.EndModel.Cylinder

open Scalar (Target)
open Harmonic (X)
open Sobolev (axis)
open Einstein (point)
open Einstein.CanonicalData (sliceIn)
open SmallGraph (cylinder openCylinder)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "S" => 𝓘(ℝ,X)

variable {a B : ℝ} {G : Target → Chart.Form Target} (H : Cylinder a B G)
    {x : X} {g l : X → Chart.Form X}

private theorem tangent_zero {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    {f : Target → V} (hf : DifferentiableAt ℝ f (point 0 x)) {w : W}
    (hx : ‖x‖ < 6) (he : ∀ y : X, ‖y‖ < 6 → L (f (point 0 y)) = w) (u : X) :
    L (fderiv ℝ f (point 0 x) (point 0 u)) = 0 := by
  have hc : L ∘ f ∘ sliceIn =ᶠ[𝓝 x] fun _ => w :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hx)).mono (fun y hy => he y hy)
  have hd := L.hasFDerivAt.comp x (hf.hasFDerivAt.comp x sliceIn.hasFDerivAt)
  have h := hd.fderiv.symm.trans (hc.fderiv_eq (𝕜 := ℝ))
  have hz : fderiv ℝ (fun _ : X => w) x = 0 := by simp
  exact DFunLike.congr_fun (h.trans hz) u

private def evaluate (u v : Target) : Chart.Form Target →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := A u v
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

include H

theorem row_zero (hx : ‖x‖ < 6) (w : Target) :
    H.reference.G (point 0 x) (axis 0) w = -w 0 := by
  rw [H.agree (H.base_mem hx)]
  exact H.model.row _ (H.base_mem hx) rfl w

theorem normal_zero (hx : ‖x‖ < 6) : H.reference.ν (point 0 x) = axis 0 := by
  have hz : point 0 x ∈ H.reference.V := H.zero_mem hx
  refine (H.reference.ν_unique hz ?_ (H.reference.time_future hz) ?_).symm
  · rw [H.row_zero hx]
    simp [axis]
  · intro w hw
    rw [H.row_zero hx,hw,neg_zero]

theorem normal_derivative (hx : ‖x‖ < 6) (u : X) :
    fderiv ℝ H.reference.ν (point 0 x) (point 0 u) = 0 := by
  have hm := H.reference.ν_smooth.contDiffAt
    (H.reference.V_open.mem_nhds (H.zero_mem hx))
  exact tangent_zero (ContinuousLinearMap.id ℝ _) (hm.differentiableAt (by simp))
    hx (fun _ hy => H.normal_zero hy) u

theorem row_derivative (hx : ‖x‖ < 6) (u : X) (v : Target) :
    fderiv ℝ H.reference.G (point 0 x) (point 0 u) (axis 0) v = 0 ∧
      fderiv ℝ H.reference.G (point 0 x) (point 0 u) v (axis 0) = 0 := by
  have hd := (H.reference.G_smooth.contDiffAt
    (H.reference.V_open.mem_nhds (H.zero_mem hx))).differentiableAt (by simp)
  refine ⟨tangent_zero (evaluate (axis 0) v) hd hx (fun _ hy => H.row_zero hy v) u,
    tangent_zero (evaluate v (axis 0)) hd (w := -v 0) hx ?_ u⟩
  intro y hy
  change H.reference.G (point 0 y) v (axis 0) = _
  rw [H.reference.isMetricOn.symm _ (H.zero_mem hy),H.row_zero hy]

theorem first_form (h : Base G g l) (hx : ‖x‖ < 6) (u v : X) :
    inducedField S D₄ H.reference.zeroLevel H.reference.g x u v = g x u v := by
  rw [H.reference.zeroLevel_metric (H.zero_mem hx),H.agree (H.base_mem hx)]
  exact h.first x hx u v

theorem second_form (h : Base G g l) (hx : ‖x‖ < 6) (u v : X) :
    inducedField S D₄ H.reference.zeroLevel H.reference.k x u v = -l x u v := by
  have hz := H.zero_mem hx
  have hj := (H.agree.eventuallyEq_of_mem
    ((SmallGraph.cylinder_open a 6).mem_nhds (H.base_mem hx))).fderiv_eq (𝕜 := ℝ)
  rw [inducedField_apply,H.reference.zeroLevel_deriv hz,H.reference.zeroLevel_deriv hz,
    Reference.zeroLevel,← H.reference.K_pullback hz,H.reference.K_apply hz,
    H.normal_derivative hx,zero_add,H.normal_zero hx,
    H.reference.isMetricOn.christoffel_lower hz,
    (H.row_derivative hx u (point 0 v)).1,(H.row_derivative hx v (point 0 u)).2,
    hj,h.velocity x hx]
  ring

end Curvature.Registration.EndModel.Cylinder
