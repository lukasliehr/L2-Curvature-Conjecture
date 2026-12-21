import Curvature.Initial.Coercivity.Setting.Length
import Curvature.Initial.Coercivity.Setting.Uniform

/-!
# Chain rule through second order in a chordal chart

Definition 59.1 (`st:initial-coercivity:setting`). When differentiating
a coordinate velocity, the normal component supplies exactly the
connection correction in the Hessian term.
-/

open Filter Metric Set Manifold
open scoped Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.Coercivity
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart project)
open Sobolev (axis)

variable {ν : Sphere} (e : Frame ν) {v : Plane} {F : Sphere → ℝ}

theorem velocity_tangent (hv : v ∈ disk) (a : Plane) :
    ⟪CapArea.image e v,velocity (CapArea.image e) a v⟫ = 0 := by
  let Y := CapArea.image e
  have hd : DifferentiableAt ℝ Y v :=
    ((CapArea.smooth_image e).contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  have he : (fun y => ⟪Y y,Y y⟫) =ᶠ[𝓝 v] fun _ => (1:ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hv] with y hy
    rw [real_inner_self_eq_norm_sq,CapArea.image_norm e hy,one_pow]
  have hh := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) a
  rw [inner_deriv hd hd,real_inner_comm (Y v),fderiv_const_apply,zero_apply] at hh
  change ⟪Y v,fderiv ℝ Y v a⟫ = 0
  linarith

def tangent (hv : v ∈ disk) (a : Plane) : planeAt (chart e v) :=
  ⟨velocity (CapArea.image e) a v,by
    rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right,
      CapArea.chart_apply e hv]
    exact velocity_tangent e hv a⟩

def acceleration (e : Frame ν) (a b : Plane) (v : Plane) :=
  project (chart e v) (velocity (velocity (CapArea.image e) b) a v)

theorem acceleration_eq (hv : v ∈ disk) (a b : Plane) :
    (acceleration e a b v).val = velocity (velocity (CapArea.image e) b) a v +
      symbol (chart e v).val (tangent e hv a).val (tangent e hv b).val := by
  have h₁ := ((CapArea.smooth_image e).contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt
    (by simp)
  have h₂ := ((velocity_smooth (CapArea.smooth_image e) b).contDiffAt
    (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  exact projected_derivative h₁ h₂ (CapArea.chart_apply e hv).symm
    ((isOpen_ball.eventually_mem hv).mono fun _ hy => velocity_tangent e hy b) a

theorem chain_first (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 2 F) (hv : v ∈ disk) (a : Plane) :
    velocity (F ∘ chart e) a v =
      fderiv ℝ (ext F) (CapArea.image e v) (velocity (CapArea.image e) a v) := by
  have hg := ext_smooth hf (chart e v) (by exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [CapArea.chart_apply e hv] at hg
  have hi := ((CapArea.smooth_image e).contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt
    (by simp)
  have he : F ∘ chart e =ᶠ[𝓝 v] ext F ∘ CapArea.image e := by
    filter_upwards [isOpen_ball.mem_nhds hv] with y hy
    rw [Function.comp_apply,Function.comp_apply,← CapArea.chart_apply e hy,ext_unit]
  rw [velocity,he.fderiv_eq,fderiv_comp _ (hg.differentiableAt (by norm_num)) hi]
  rfl

theorem first_jet (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 2 F) (hv : v ∈ disk) (a : Plane) :
    velocity (F ∘ chart e) a v = jet F 1 (chart e v).val ![(tangent e hv a).val] := by
  rw [chain_first e hf hv,jet_first,CapArea.chart_apply e hv]
  rfl

theorem second_jet (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) 2 F) (hv : v ∈ disk) (a b : Plane) :
    velocity (velocity (F ∘ chart e) b) a v =
      jet F 2 (chart e v).val ![(tangent e hv a).val,(tangent e hv b).val] +
      jet F 1 (chart e v).val ![(acceleration e a b v).val] := by
  have hs : ContDiffAt ℝ 2 (ext F) (chart e v).val :=
    ext_smooth hf _ (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  rw [jet_second hs,jet_first,acceleration_eq e hv]
  have hg := hs
  rw [CapArea.chart_apply e hv] at hg
  have hi := ((CapArea.smooth_image e).contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt
    (by simp)
  have hd := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := ((velocity_smooth (CapArea.smooth_image e) b).contDiffAt
    (isOpen_ball.mem_nhds hv)).differentiableAt (by simp)
  have he : velocity (F ∘ chart e) b =ᶠ[𝓝 v]
      fun y => fderiv ℝ (ext F) (CapArea.image e y) (velocity (CapArea.image e) b y) :=
    (isOpen_ball.eventually_mem hv).mono fun _ hy => chain_first e hf hy b
  have hh := ((hd.comp v hi.hasFDerivAt).clm_apply h₂.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hh
  rw [velocity,he.fderiv_eq,hh,CapArea.chart_apply e hv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
    Matrix.cons_val_zero,map_add,symbol_apply,tangent,velocity]
  ring

end Curvature.Initial.Coercivity
