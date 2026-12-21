import Curvature.Initial.CapArea.Inverse

/-!
# Smooth diffeomorphism away from the antipode

For `st:fm085-1:cap-area` both maps are total representatives
on the ambient spaces. The smoothness assertions are restricted
to the actual open source and target.
-/

open Filter MeasureTheory Metric Set Module Function
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapArea
open Angular (Sphere Space)

variable {ν : Sphere} (e : Frame ν)

theorem ambient_smooth : ContDiffOn ℝ ∞ (fun v => (chart e v).val) disk :=
  (smooth_image e).congr (fun _ hv => chart_apply e hv)

theorem chart_smooth : ContMDiffOn 𝓘(ℝ, Plane) (𝓡 2) ∞ (chart e) disk := by
  have hh := ambient_smooth e
  rw [contMDiffOn_iff_target]
  refine ⟨Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr hh.continuousOn,?_⟩
  intro w
  let U : _ ≃ₗᵢ[ℝ] _ := (OrthonormalBasis.fromOrthogonalSpanSingleton 2
    (ne_zero_of_mem_unit_sphere (-w))).repr
  have h₁ := (U.contDiff.comp_contDiffOn (contDiffOn_stereoToFun (n := ∞))).contMDiffOn
  convert! h₁.comp' hh.contMDiffOn using 1
  ext x
  have he : (chart e x).val = -w.val ↔ ⟪(chart e x).val,-w.val⟫ = 1 :=
    (inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere (chart e x))
      (show ‖-w.val‖ = 1 by simp)).symm
  simp [extChartAt,chartAt,ChartedSpace.chartAt,Subtype.ext_iff,he,real_inner_comm]

theorem smooth_inverse : ContDiffOn ℝ ∞ (inverse e) {x : Space | -1 < height ν x} := by
  have hh : ContDiff ℝ ∞ (height ν) := contDiff_id.inner ℝ contDiff_const
  have hp : ∀ x ∈ {x : Space | -1 < height ν x}, 0 < (1 + height ν x)/2 :=
    fun _ hx => half_pos (by linarith [show -1 < height ν _ from hx])
  have hd : ContDiffOn ℝ ∞ (denominator ν) {x : Space | -1 < height ν x} :=
    ((contDiffOn_const.add hh.contDiffOn).div_const _).sqrt (fun _ hx => (hp _ hx).ne')
  exact (hd.inv (fun x hx => (Real.sqrt_pos.mpr (hp x hx)).ne')).smul
    (drop e).contDiff.contDiffOn

theorem inverse_smooth :
    ContMDiffOn (𝓡 2) 𝓘(ℝ,Plane) ∞ (fun w : Sphere => inverse e w.val) {-ν}ᶜ :=
  (smooth_inverse e).contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn
    (fun _ hw => height_lt (mem_compl_singleton_iff.mp hw))

def localChart : OpenPartialHomeomorph Plane Sphere where
  toFun := chart e
  invFun w := inverse e w.val
  source := disk
  target := {-ν}ᶜ
  map_source' _ hv := chart_ne e hv
  map_target' _ hw := inverse_mem e hw
  left_inv' _ hv := left_inv e hv
  right_inv' _ hw := right_inv e hw
  open_source := isOpen_ball
  open_target := isClosed_singleton.isOpen_compl
  continuousOn_toFun := (chart_smooth e).continuousOn
  continuousOn_invFun := (inverse_smooth e).continuousOn

theorem diffeomorphism :
    ContMDiffOn 𝓘(ℝ,Plane) (𝓡 2) ∞ (localChart e) disk ∧
    ContMDiffOn (𝓡 2) 𝓘(ℝ,Plane) ∞ (localChart e).symm {-ν}ᶜ ∧
    BijOn (chart e) disk {-ν}ᶜ :=
  ⟨chart_smooth e,inverse_smooth e,(localChart e).bijOn⟩

end Curvature.Initial.CapArea
