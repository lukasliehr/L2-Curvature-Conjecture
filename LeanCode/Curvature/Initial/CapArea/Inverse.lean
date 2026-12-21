import Curvature.Initial.CapArea.Basic

/-!
# Inverting the equal-area disk chart

For `st:fm085-1:cap-area`, the tangent projection has the
precise norm that cancels the scale factor. The sole exceptional
point is the antipode.
-/

open Filter MeasureTheory Metric Set Module
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.CapArea
open Angular (Sphere Space planeAt planeAt_eq abs_inner_unit_le)

variable {ν w : Sphere} (e : Frame ν) {v : Plane}

def project (ν : Sphere) : Space →L[ℝ] planeAt ν :=
  ((ContinuousLinearMap.id ℝ Space) - (innerSL ℝ ν.val).smulRight ν.val).codRestrict _ (by
    intro x
    rw [planeAt_eq,Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪ν.val,x - ⟪ν.val,x⟫ • ν.val⟫ = 0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    ring)

def drop : Space →L[ℝ] Plane :=
  e.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp (project ν)

theorem lift_drop (x : Space) : lift e (drop e x) = x - height ν x • ν.val := by
  change (e.repr.symm (e.repr (project ν x))).val = _
  rw [LinearIsometryEquiv.symm_apply_apply,height,real_inner_comm]
  rfl

theorem drop_lift (v : Plane) : drop e (lift e v) = v := by
  apply lift_injective e
  rw [lift_drop,height,real_inner_comm,lift_orthogonal,zero_smul,sub_zero]

theorem drop_centre : drop e ν.val = 0 := by
  apply lift_injective e
  rw [lift_drop,height,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,one_smul,
    sub_self,map_zero]

theorem drop_coord (x : Space) (i : Fin 2) : drop e x i = ⟪x,(e i).val⟫ := by
  change e.repr (project ν x) i = _
  rw [e.repr_apply_apply]
  have ho : ⟪ν.val,(e i).val⟫ = 0 := by
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← planeAt_eq]
    exact (e i).property
  change ⟪(e i).val,x - ⟪ν.val,x⟫ • ν.val⟫ = _
  rw [real_inner_comm,inner_sub_left,real_inner_smul_left,ho,mul_zero,sub_zero]

theorem height_lt (hw : w ≠ -ν) : -1 < height ν w.val := by
  have hn : ⟪w.val,ν.val⟫ ≠ -1 := fun h =>
    hw (Subtype.ext ((inner_eq_neg_one_iff_of_norm_eq_one
      (norm_eq_of_mem_sphere w) (norm_eq_of_mem_sphere ν)).mp h))
  exact lt_of_le_of_ne (abs_le.mp (abs_inner_unit_le w ν)).1 hn.symm

def denominator (ν : Sphere) (x : Space) := Real.sqrt ((1+height ν x)/2)

def inverse (x : Space) := (denominator ν x)⁻¹ • drop e x

theorem denominator_pos (hw : w ≠ -ν) : 0 < denominator ν w.val :=
  Real.sqrt_pos.mpr (by linarith [height_lt hw])

theorem inverse_norm (hw : w ≠ -ν) : ‖inverse e w.val‖^2 = 2*(1-height ν w.val) := by
  have he : ‖drop e w.val‖^2 = 1 - height ν w.val ^ 2 := by
    rw [← norm_lift e,lift_drop,norm_sub_sq_real,real_inner_smul_right,norm_smul,
      norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,Real.norm_eq_abs,mul_one,sq_abs]
    unfold height
    ring
  have hd : denominator ν w.val ^ 2 = (1+height ν w.val)/2 :=
    Real.sq_sqrt (by linarith [height_lt hw])
  rw [inverse,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (denominator_pos hw).le),
    mul_pow,he,inv_pow,hd]
  have hh : 0 < 1+height ν w.val := by linarith [height_lt hw]
  field_simp
  ring

theorem inverse_mem (hw : w ≠ -ν) : inverse e w.val ∈ disk := by
  rw [disk_iff]
  nlinarith [inverse_norm e hw,height_lt hw]

theorem right_inv (hw : w ≠ -ν) : chart e (inverse e w.val) = w := by
  have h₁ : 1-‖inverse e w.val‖^2/2 = height ν w.val := by rw [inverse_norm e hw]; ring
  have h₂ : scale (inverse e w.val) = denominator ν w.val := by
    rw [scale,denominator,inverse_norm e hw]
    congr 1
    ring
  apply Subtype.ext
  rw [chart_apply e (inverse_mem e hw),image,h₁,h₂,inverse,map_smul,
    smul_inv_smul₀ (denominator_pos hw).ne',lift_drop,add_comm,sub_add_cancel]

theorem left_inv (hv : v ∈ disk) : inverse e (chart e v).val = v := by
  have hd : denominator ν (image e v) = scale v := by
    rw [denominator,height_image,scale]
    congr 1
    ring
  rw [chart_apply e hv,inverse,hd,image,map_add,map_smul,map_smul,drop_centre,
    drop_lift,smul_zero,zero_add,inv_smul_smul₀ (scale_pos hv).ne']

theorem chart_injective : InjOn (chart e) disk :=
  (show LeftInvOn (fun w : Sphere => inverse e w.val) (chart e) disk from
    fun _ hv => left_inv e hv).injOn

theorem chart_ne (hv : v ∈ disk) : chart e v ≠ -ν := by
  have hh : height ν (chart e v).val = 1-‖v‖^2/2 := by rw [chart_apply e hv,height_image]
  intro h
  rw [h] at hh
  change ⟪-ν.val,ν.val⟫ = _ at hh
  rw [inner_neg_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at hh
  nlinarith [radicand hv]

theorem chart_range : chart e '' disk = {-ν}ᶜ := by
  ext w
  rw [mem_compl_singleton_iff]
  exact ⟨by rintro ⟨v,hv,rfl⟩; exact chart_ne e hv,
    fun hw => ⟨_,inverse_mem e hw,right_inv e hw⟩⟩

end Curvature.Initial.CapArea
