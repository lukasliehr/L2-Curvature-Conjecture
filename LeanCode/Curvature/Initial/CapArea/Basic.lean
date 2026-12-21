import Curvature.Angular.CrossMap.Jacobian
import Curvature.Angular.Arc.Circle
import Curvature.Sobolev.SchwartzCoordinates

/-!
# Equal-area coordinates on the two-sphere

For `st:fm085-1:cap-area` take any orthonormal basis of the
tangent plane at the centre. The formula for the ambient vector
is used only on the open disk of radius two.
-/

open Filter MeasureTheory Metric Set Module
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapArea
open Angular (Sphere Space planeAt planeAt_eq)

abbrev Plane := Angular.ChartPlane
abbrev Frame (ν : Sphere) := OrthonormalBasis (Fin 2) ℝ (planeAt ν)

def disk := ball (0:Plane) 2

def frame (ν : Sphere) : Frame ν :=
  (stdOrthonormalBasis ℝ (planeAt ν)).reindex
    (finCongr (Angular.planeAt_finrank ν))

variable {ν : Sphere} (e : Frame ν) {v : Plane}

def lift : Plane →L[ℝ] Space :=
  (planeAt ν).subtypeL.comp e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem lift_inner (u v : Plane) : ⟪lift e u,lift e v⟫ = ⟪u,v⟫ :=
  e.repr.symm.inner_map_map _ _

@[simp] theorem norm_lift (v : Plane) : ‖lift e v‖ = ‖v‖ := e.repr.symm.norm_map _

theorem lift_injective : Function.Injective (lift e) :=
  fun _ _ h => e.repr.symm.injective (Subtype.ext h)

theorem lift_orthogonal (v : Plane) : ⟪ν.val,lift e v⟫ = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← planeAt_eq]
  exact (e.repr.symm v).property

theorem lift_eq (v : Plane) : lift e v = ∑ i, v i • (e i).val := by
  have he := congrArg Subtype.val (e.sum_repr (e.repr.symm v))
  simp only [LinearIsometryEquiv.apply_symm_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower] at he
  exact he.symm

def height (ν : Sphere) (w : Space) := ⟪w,ν.val⟫

def scale (v : Plane) := Real.sqrt (1 - ‖v‖^2/4)

def image (v : Plane) : Space :=
  (1-‖v‖^2/2) • ν.val + scale v • lift e v

theorem disk_iff : v ∈ disk ↔ ‖v‖ < 2 := mem_ball_zero_iff

theorem radicand (hv : v ∈ disk) : 0 < 1 - ‖v‖^2/4 := by
  nlinarith [disk_iff.mp hv,norm_nonneg v]

theorem scale_pos (hv : v ∈ disk) : 0 < scale v := Real.sqrt_pos.mpr (radicand hv)

theorem scale_sq (hv : v ∈ disk) : scale v^2 = 1 - ‖v‖^2/4 :=
  Real.sq_sqrt (radicand hv).le

theorem image_norm (hv : v ∈ disk) : ‖image e v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [image,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,lift_orthogonal]
  simp only [norm_smul,Real.norm_eq_abs,norm_eq_of_mem_sphere,norm_lift,
    mul_pow,sq_abs,scale_sq hv]
  ring

theorem height_image (v : Plane) : height ν (image e v) = 1-‖v‖^2/2 := by
  rw [height,real_inner_comm,image,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,lift_orthogonal,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
  ring

open scoped Classical in
def chart (v : Plane) : Sphere :=
  if h : v ∈ disk then ⟨image e v,by simpa using image_norm e h⟩ else ν

theorem chart_apply (hv : v ∈ disk) : (chart e v).val = image e v := by
  rw [chart,dif_pos hv]

theorem chart_radius (hv : v ∈ disk) : ‖(chart e v).val - ν.val‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [chart_apply e hv,norm_sub_sq_real,image_norm e hv,norm_eq_of_mem_sphere]
  change 1^2 - 2*height ν (image e v) + 1^2 = _
  rw [height_image]
  ring

theorem smooth_image : ContDiffOn ℝ ∞ (image e) disk := by
  have h : ContDiff ℝ ∞ (fun v : Plane => ‖v‖ ^ 2) := contDiff_id.norm_sq ℝ
  exact (contDiffOn_const.sub (h.contDiffOn.div_const _)).smul contDiffOn_const |>.add
    (((contDiffOn_const.sub (h.contDiffOn.div_const _)).sqrt
      (fun _ hv => (radicand hv).ne')).smul (lift e).contDiff.contDiffOn)

end Curvature.Initial.CapArea
