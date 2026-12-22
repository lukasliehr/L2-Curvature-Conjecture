import Curvature.Initial.PacketInput
import Curvature.Initial.ScalarSigns
import Curvature.FIO.Branch.Mixed
import Curvature.Extension.Ball.Density.Radial

/-!
# Frequency derivative of a selected phase

Lemma `st:fd028-2:chart`. The chosen phase determines the chart
at the frequency direction. Reflection of frequency on the minus
branch cancels the sign in front of the homogeneous phase.
-/

open Filter Set Manifold Metric
open scoped ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.SelectedChart
open Angular (Sphere planeAt)
open Initial.PacketInput (Input Parameters)
open Initial.Bounds (Φ)
open Initial.Differentiate (unit unit_apply)
open Initial.Inversion (p)
open Optical.NormalData (plus minus)
open Branch (Sign homogeneous deviation mixed)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Extension.Ball.Density
open Initial.Coercivity (gradient gradient_pair ext_unit ext_smooth angularD)

variable {P : Parameters} {ε : ℝ} (D : Input P ε) {ξ : X}

private theorem radius_eq : Radial.radius (0:X) = fun ξ => ‖ξ‖ := by
  ext
  simp [Radial.radius]

private theorem direction_eq (hξ : ξ ≠ 0) : Radial.unit 0 ξ = (unit ξ).val := by
  rw [Radial.unit,sub_zero,unit_apply hξ]

theorem gradient_plus (x : X) (hξ : ξ ≠ 0) (v : X) :
    fderiv ℝ (homogeneous D.u x) ξ v = ⟪Φ D.u (unit ξ) x,v⟫ := by
  let w := unit ξ
  let F : Sphere → ℝ := fun z => D.u (x,z)
  let Z := Initial.Coercivity.ext F
  let L := fderiv ℝ (Radial.unit 0) ξ
  have hn : ξ - 0 ≠ 0 := by rwa [sub_zero]
  have hc : ContDiffAt ℝ ∞ Z (Radial.unit 0 ξ) := by
    rw [direction_eq hξ]
    exact ext_smooth (D.graph.angular x) w le_rfl
  have hd := (hc.differentiableAt (by simp)).hasFDerivAt.comp ξ
    ((Radial.unit_smooth hn).differentiableAt (by simp)).hasFDerivAt
  have he : homogeneous D.u x =ᶠ[𝓝 ξ] fun η => Radial.radius 0 η * (Z ∘ Radial.unit 0) η := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show ξ ∈ ({0}ᶜ : Set X) from hξ)] with η hη
    rw [Function.comp_apply,direction_eq (show η ≠ 0 from hη),radius_eq]
    exact congrArg (‖η‖ * ·) (ext_unit F (unit η)).symm
  have he' := (((Radial.radius_smooth hn).differentiableAt (by simp)).hasFDerivAt.fun_mul hd).fderiv
  have ht : L v ∈ planeAt w := by
    rw [Angular.planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [← direction_eq hξ,real_inner_comm]
    exact Radial.orthogonal hn v
  have hpair : fderiv ℝ Z (Radial.unit 0 ξ) (L v) = ⟪(Initial.Coercivity.gradient F w).val,L v⟫ := by
    rw [direction_eq hξ]
    exact (gradient_pair F w ⟨L v,ht⟩).symm
  have hzero : ⟪(Initial.Coercivity.gradient F w).val,w.val⟫ = 0 := by
    rw [real_inner_comm,← Submodule.mem_orthogonal_singleton_iff_inner_right,
      ← Angular.planeAt_eq]
    exact (Initial.Coercivity.gradient F w).property
  have hu : Radial.radius 0 ξ • L v = v - ⟪w.val,v⟫ • w.val := by
    rw [← direction_eq hξ]
    exact Radial.unit_deriv hn v
  rw [he.fderiv_eq,he',add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    ContinuousLinearMap.comp_apply,Radial.radius_deriv hn]
  change Radial.radius 0 ξ * (fderiv ℝ Z (Radial.unit 0 ξ) (L v)) +
    Z (Radial.unit 0 ξ) * ⟪Radial.unit 0 ξ,v⟫ = ⟪F w • w.val + (Initial.Coercivity.gradient F w).val,v⟫
  rw [hpair,← real_inner_smul_right,hu,inner_sub_right,real_inner_smul_right,hzero,
    inner_add_left,real_inner_smul_left,direction_eq hξ]
  change _ + Initial.Coercivity.ext F w.val * ⟪w.val,v⟫ = _
  rw [ext_unit]
  ring

def direction (σ : Sign) (ξ : X) := if σ = plus then unit ξ else -unit ξ

theorem gradient_signed (σ : Sign) (x : X) (hξ : ξ ≠ 0) :
    fderiv ℝ (homogeneous (p D.u σ) x) ξ = innerSL ℝ (Φ D.u (direction σ ξ) x) := by
  rcases Optical.NormalData.signs σ with rfl|rfl
  · rw [p,Optical.NormalData.signed_plus,direction,if_pos rfl]
    exact ContinuousLinearMap.ext (gradient_plus D x hξ)
  have he : homogeneous (p D.u minus) x =ᶠ[𝓝 ξ] fun η => -homogeneous D.u x (-η) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show ξ ∈ ({0}ᶜ : Set X) from hξ)] with η hη
    rw [homogeneous,p,Optical.NormalData.signed_minus,homogeneous,norm_neg,
      Initial.ScalarSigns.unit_neg (show η ≠ 0 from hη),mul_neg]
  have hs : DifferentiableAt ℝ (homogeneous D.u x) (-ξ) := by
    have hh := ((D.graph.angular x) _).comp (-ξ) (Branch.smooth_unit (neg_ne_zero.mpr hξ))
    exact ((contDiffAt_id.norm ℝ (neg_ne_zero.mpr hξ)).mul hh.contDiffAt).differentiableAt
      (by simp)
  have hn := (hs.hasFDerivAt.comp ξ (hasFDerivAt_id (𝕜 := ℝ) ξ).neg).neg
  rw [he.fderiv_eq]
  have hmp : minus ≠ plus := by
    intro he
    have := congrArg Subtype.val he
    norm_num [minus,plus] at this
  erw [hn.fderiv,direction,if_neg hmp]
  ext1 v
  simp only [neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,inner_neg_right,
    neg_neg,gradient_plus D x (neg_ne_zero.mpr hξ),Initial.ScalarSigns.unit_neg hξ,innerSL_apply_apply]

end Curvature.FIO.SelectedChart
