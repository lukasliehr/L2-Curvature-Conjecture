import Curvature.Sharp.Single.Local
import Curvature.Sharp.Majorant
import Curvature.Measure.Holder

/-!
# The integrated multiplier as a bounded linear map

Time integration is along each spatial ray. The exceptional set can
depend on the input class, but each resulting path is defined at
every time and is continuous on the closed interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class)

abbrev SlabL2 (T : ℝ) := Lp ℂ 2 (slab T)
abbrev Path (T : ℝ) := C(Icc 0 T,L2Class 2 ℂ)

variable {T : ℝ} {v u : ℝ × X → ℂ}

theorem majorant_mul (T : ℝ) (hv : StronglyMeasurable v) (hu : StronglyMeasurable u) :
    eLpNorm (majorant T (v*u)) 2 volume ≤ Q T v * eLpNorm u 2 (slab T) := by
  rw [← xt_two hu.aestronglyMeasurable,xt]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
    (measurable_xt T hu 2).aestronglyMeasurable ?_
  filter_upwards [ray_le T v] with x hx
  rw [enorm_eq_self,enorm_eq_self,majorant,← eLpNorm_one_eq_lintegral_enorm]
  have h := eLpNorm_le_mul_of_ae_le_mul (p := 2) (q := 2) (r := 1)
    (μ := time T) (f := fun s => v (s,x)) (g := fun s => u (s,x)) (h := fun s => (v*u) (s,x))
    (hv.comp_measurable measurable_prodMk_right).aestronglyMeasurable
    (hu.comp_measurable measurable_prodMk_right).aestronglyMeasurable zero_le_one
    (.of_forall fun s => by rw [Pi.mul_apply,norm_mul,one_mul])
  rw [ENNReal.ofReal_one,one_mul] at h
  exact h.trans (mul_le_mul_left hx _)

namespace Multiplier
variable (V : Multiplier T)

def product (u : SlabL2 T) : ℝ × X → ℂ := ⇑V.val * ⇑u

theorem product_measurable (u : SlabL2 T) : StronglyMeasurable (V.product u) :=
  V.val.stronglyMeasurable.mul (Lp.stronglyMeasurable u)

theorem majorant_bound (u : SlabL2 T) :
    eLpNorm (majorant T (V.product u)) 2 volume ≤ Q T V.val * ‖u‖ₑ := by
  rw [Lp.enorm_def]
  exact majorant_mul T V.val.stronglyMeasurable (Lp.stronglyMeasurable u)

theorem majorant_finite (u : SlabL2 T) : eLpNorm (majorant T (V.product u)) 2 volume < ⊤ :=
  (V.majorant_bound u).trans_lt (ENNReal.mul_lt_top V.property.finite enorm_lt_top)

theorem ray_finite (u : SlabL2 T) : ∀ᵐ x ∂volume, majorant T (V.product u) x < ⊤ :=
  inner_finite (by norm_num : (1:ℝ≥0∞) ≤ 2) (measurable_majorant T (V.product_measurable u))
    (V.majorant_finite u)

def path (u : SlabL2 T) : Path T :=
  primitivePath ENNReal.ofNat_ne_top (V.product_measurable u) (V.majorant_finite u)

theorem path_ae (u : SlabL2 T) (t : Icc 0 T) :
    ⇑(V.path u t) =ᵐ[volume] fun x => ∫ s in Icc 0 t.val, V.val (s,x) * u (s,x) ∂time T := by
  refine (primitivePath_ae ENNReal.ofNat_ne_top (V.product_measurable u)
    (V.majorant_finite u) t).trans ?_
  filter_upwards [V.ray_finite u] with x hx using primitive_eq hx t.val

theorem path_bound (u : SlabL2 T) : ‖V.path u‖ₑ ≤ Q T V.val * ‖u‖ₑ :=
  (primitivePath_norm ENNReal.ofNat_ne_top (V.product_measurable u)
    (V.majorant_finite u)).trans (V.majorant_bound u)

theorem path_add (u w : SlabL2 T) : V.path (u+w) = V.path u + V.path w := by
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  refine (V.path_ae _ t).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
  filter_upwards [ae_rays (Lp.coeFn_add u w),V.path_ae u t,V.path_ae w t,
    V.ray_finite u,V.ray_finite w] with x he hu hw h₁ h₂
  rw [Pi.add_apply,hu,hw]
  have hi (z : SlabL2 T) (h : majorant T (V.product z) x < ⊤) :
      IntegrableOn (fun s => V.val (s,x) * z (s,x)) (Icc 0 t.val) (time T) :=
    (ray_integrable (V.product_measurable z) h).integrableOn
  rw [← integral_add (hi u h₁) (hi w h₂)]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [he] with s hs
  rw [hs,Pi.add_apply,mul_add]

theorem path_smul (c : ℂ) (u : SlabL2 T) : V.path (c • u) = c • V.path u := by
  apply ContinuousMap.ext
  intro t
  apply Lp.ext
  refine (V.path_ae _ t).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c (V.path u t)).symm)
  filter_upwards [ae_rays (Lp.coeFn_smul c u),V.path_ae u t] with x he hu
  rw [Pi.smul_apply,hu,← integral_smul]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [he] with s hs
  rw [hs,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

def action : SlabL2 T →L[ℂ] Path T :=
  LinearMap.mkContinuous
    ({ toFun := V.path, map_add' := V.path_add, map_smul' := V.path_smul } :
      SlabL2 T →ₗ[ℂ] Path T)
    (Q T V.val).toReal fun u => by
      have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top V.property.finite enorm_lt_top).ne
        (V.path_bound u)
      rw [ENNReal.toReal_mul,toReal_enorm,toReal_enorm] at hh
      exact hh

theorem action_apply (u : SlabL2 T) : V.action u = V.path u := rfl

theorem action_norm : ‖V.action‖ₑ ≤ Q T V.val := by
  rw [← ofReal_norm,← ENNReal.ofReal_toReal V.property.finite.ne]
  exact ENNReal.ofReal_le_ofReal (V.action.opNorm_le_bound ENNReal.toReal_nonneg
    fun u => by
      have hh := ENNReal.toReal_mono (ENNReal.mul_lt_top V.property.finite enorm_lt_top).ne
        (V.path_bound u)
      rw [ENNReal.toReal_mul,toReal_enorm,toReal_enorm] at hh
      exact hh)

end Multiplier
end Curvature.Sharp
