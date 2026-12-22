import Curvature.FIO.Coercivity.Radial

/-!
# Direction cosines on the two frequency spaces

For Lemma 26.11 (`st:fd028-2:coercivity`), direction cosines
act on all scalar L² classes, preserve each annulus and commute
with the actual radius product. Their square sum is the identity
on classes because the frequency origin is null.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ComplexConjugate
noncomputable section

namespace Curvature.FIO.Coercivity
open Initial.Inversion (Band Dstar)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Sobolev (l2_norm_sq l2_sq_integrable)

def direction (j : Fin 3) (ξ : X) := ‖ξ‖⁻¹ * ξ j

theorem direction_le (j : Fin 3) (ξ : X) : ‖direction j ξ‖ ≤ 1 := by
  by_cases h : ξ = 0
  · simp [direction,h]
  rw [direction,norm_mul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀
    (norm_pos_iff.mpr h),mul_one]
  exact PiLp.norm_apply_le ξ j

theorem direction_mul (j : Fin 3) (ξ : X) : direction j ξ * ‖ξ‖ = ξ j := by
  by_cases h : ξ = 0
  · simp [h]
  rw [direction,mul_right_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),one_mul]

theorem sum_direction {ξ : X} (h : ξ ≠ 0) : ∑ j, (direction j ξ)^2 = 1 := by
  simp only [direction,mul_pow,← Finset.mul_sum]
  rw [← EuclideanSpace.real_norm_sq_eq,← mul_pow,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),one_pow]

private theorem direction_mem (j : Fin 3) :
    MemLp (fun ξ => (direction j ξ : ℂ)) ⊤ volume := by
  have hm : Measurable (direction j) := by unfold direction; fun_prop
  exact memLp_top_of_bound (Complex.measurable_ofReal.comp hm).aestronglyMeasurable 1
    (.of_forall fun ξ => (Complex.norm_real _).trans_le (direction_le j ξ))

def cosine (j : Fin 3) : Scalar →L[ℂ] Scalar :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2 ((direction_mem j).toLp _)

theorem cosine_ae (j : Fin 3) (f : Scalar) :
    ⇑(cosine j f) =ᵐ[volume] fun ξ => (direction j ξ : ℂ) * f ξ := by
  have hh := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) ((direction_mem j).toLp _) f
  filter_upwards [hh,(direction_mem j).coeFn_toLp] with ξ he hm
  exact he.trans (by rw [hm]; rfl)

theorem cosine_le (j : Fin 3) (f : Scalar) : ‖cosine j f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cosine_ae j f] with ξ he
  rw [he,norm_mul,Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (direction_le _ _)

theorem cosine_radial (j : Fin 3) {f g : Scalar} (h : Radial f g) :
    Radial (cosine j f) (cosine j g) := by
  filter_upwards [h,cosine_ae j f,cosine_ae j g] with ξ he hf hg
  rw [hg,hf,he,Complex.real_smul,Complex.real_smul,mul_left_comm]

theorem cosine_coord (j : Fin 3) {f g : Scalar} (h : Radial f g) :
    ⇑(cosine j g) =ᵐ[volume] fun ξ => (ξ j : ℂ) * f ξ := by
  filter_upwards [h,cosine_ae j g] with ξ he hg
  rw [hg,he,Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,direction_mul]

def angle (j : Fin 3) : Dstar →ₗ[ℂ] Dstar :=
  ((cosine j).toLinearMap.comp Dstar.subtype).codRestrict Dstar (by
    intro f
    refine ⟨Initial.Inversion.band f,?_⟩
    change ∀ᵐ ξ ∂volume, ξ ∉ (Initial.Inversion.band f).shell → cosine j f.val ξ = 0
    filter_upwards [cosine_ae j f.val,Initial.Inversion.supported f] with ξ he hf ho
    rw [he,hf ho,mul_zero])

theorem angle_val (j : Fin 3) (f : Dstar) : (angle j f).val = cosine j f.val := rfl

theorem angle_le (j : Fin 3) (f : Dstar) : ‖(angle j f).val‖ ≤ ‖f.val‖ := cosine_le _ _

theorem angle_r (j : Fin 3) (f : Dstar) : angle j (r f) = r (angle j f) :=
  Subtype.ext ((cosine_radial j (radial_core f)).unique (radial_core (angle j f)))

theorem sum_cosine (f : Scalar) : ∑ j, cosine j (cosine j f) = f := by
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun j => cosine j (cosine j f))).trans ?_
  filter_upwards [ae_all_iff.mpr (fun j => cosine_ae j (cosine j f)),
    ae_all_iff.mpr (fun j => cosine_ae j f),Measure.ae_ne volume (0:X)] with ξ hh ha hξ
  simp only [hh,ha,← mul_assoc,← sq,← Complex.ofReal_pow,← Finset.sum_mul,
    ← Complex.ofReal_sum,sum_direction hξ,Complex.ofReal_one,one_mul]

theorem sum_angle (f : Dstar) : ∑ j, angle j (angle j f) = f := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact sum_cosine f.val

theorem cosine_norm (f : Scalar) : ∑ j, ‖cosine j f‖^2 = ‖f‖^2 := by
  simp_rw [l2_norm_sq]
  rw [← integral_finsetSum _ (fun j _ => l2_sq_integrable (cosine j f))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun j => cosine_ae j f),Measure.ae_ne volume (0:X)]
    with ξ hh hξ
  simp only [hh,norm_mul,Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs,
    ← Finset.sum_mul,sum_direction hξ,one_mul]

end Curvature.FIO.Coercivity
