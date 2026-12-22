import Curvature.Initial.ShellRound.Coordinates

/-!
# Round derivatives in the projected chart

The second component has the chart Hessian term and the second
derivative of the chart parameter. All coefficients are independent
of the physical variable. Work at a fixed point before taking
ordered spatial derivatives.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.ShellRound
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis directional)
open ShellInverse (angle rep)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {V : Seed} {w : Sphere} {x : Ambient} {j l : ℕ}

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
variable (hs : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ V (x,w))

variable {η D CL CG : ℝ} {g k : Field} (U : Uniform η D CL CG g k) (B : Frame)

theorem smooth_R (hx : ‖x‖ < 7/4) :
    ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (R (phase U B)) (x,w) := by
  have ha := StripSelection.s2 U B
  have hh : (x,w) ∈ (phase U B).interiorSet :=
    StripSelection.ball_subset U B w (mem_ball_zero_iff.mpr hx)
  exact (ha.smooth_joint.contMDiffAt (ha.open_interior.mem_nhds hh)).sub
    (Inversion.flat_smooth_phase (x,w))

theorem smooth_component_R (hx : ‖x‖ < 7/4) (a : Fin l → Fin 2) (hl : l ≤ 2) :
    ContDiffAt ℝ ∞ (component (R (phase U B)) w a) x :=
  smooth_component (smooth_R U B hx) a hl

variable (i : Index) (hw : w ∈ Local.Rotation.patch 0 i)
open ShellAngular (dd)
open ShellInverse (region)

def site (i : Index) (x y : Ambient) : Source := (x,coord i y)

theorem site_smooth (x : Ambient) (w : Sphere) :
    ContDiffAt ℝ ∞ (site i x) w.val :=
  contDiffAt_const.prodMk (coord_smooth i w)

theorem site_deriv (x : Ambient) (w : Sphere) (a : Fin 2) :
    fderiv ℝ (site i x) w.val (frame w a).val = (0,first i w a) :=
  DFunLike.congr_fun (((hasFDerivAt_const x w.val).prodMk
    ((coord_smooth i w).differentiableAt (by simp)).hasFDerivAt).fderiv) _

theorem site_second (x : Ambient) (w : Sphere) (a b : Fin 2) :
    dd (site i x) w.val (frame w a).val (frame w b).val = (0,second i w a b) := by
  unfold site
  rw [ShellAngular.prod_second (contDiffAt_const (c := x)) (coord_smooth i w)]
  simp [dd,second]

variable (hv : ContDiffAt ℝ ∞ (rep V i) (x,Local.Rotation.project i w.val))

include hw in
theorem value (V : Seed) (x : Ambient) (a : Fin 0 → Fin 2) :
    component V w a x = rep V i (x,Local.Rotation.project i w.val) := by
  rw [component_zero,rep,ShellInverse.angle_project i hw]

include hw hv

theorem one (a : Fin 1 → Fin 2) :
    component V w a x = fderiv ℝ (rep V i) (x,Local.Rotation.project i w.val) (0,first i w (a 0)) := by
  have ho : site i x w.val = (x,Local.Rotation.project i w.val) := Prod.ext rfl (coord_value i w)
  have he := chart_germ V x i hw
  change _ =ᶠ[𝓝 w.val] rep V i ∘ site i x at he
  rw [component_one,he.fderiv_eq,fderiv_comp _ (show DifferentiableAt ℝ (rep V i)
    (site i x w.val) by rw [ho]; exact hv.differentiableAt (by simp))
      ((site_smooth i x w).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,ho,site_deriv]

include hs in
theorem two (a : Fin 2 → Fin 2) :
    component V w a x = dd (rep V i) (x,Local.Rotation.project i w.val) (0,first i w (a 0)) (0,first i w (a 1)) +
      fderiv ℝ (rep V i) (x,Local.Rotation.project i w.val) (0,second i w (a 0) (a 1)) := by
  have ho : site i x w.val = (x,Local.Rotation.project i w.val) := Prod.ext rfl (coord_value i w)
  have he := chart_germ V x i hw
  change _ =ᶠ[𝓝 w.val] rep V i ∘ site i x at he
  rw [component_two hs,(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  have hv' : ContDiffAt ℝ ∞ (rep V i) (site i x w.val) := ho.symm ▸ hv
  change dd (rep V i ∘ site i x) _ _ _ = _
  rw [ShellAngular.chain hv' (site_smooth i x w),ho,site_deriv,site_deriv,site_second]

end Curvature.Initial.ShellRound
