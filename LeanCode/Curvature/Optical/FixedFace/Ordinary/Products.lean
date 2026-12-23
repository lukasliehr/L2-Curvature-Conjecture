import Curvature.Optical.PlaneEnergy.Products
import Curvature.Optical.PlaneEnergy.RayBound

/-!
# Products with a factor of small ray norm

For `st:first-optical:fixed-ordinary:energy`. The ray products of the plane energy for continuous
functions in place of lengths of tensors, so that a sum of lengths can be used as one factor.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X slab)
open Sharp.Frame (SlabField Smooth)
open Planar (Base strip)

/-- The ray norm of a function, the supremum over x of the `L²` norm in time. -/
def rayNorm (s : ℝ) (f : Base → ℝ) : ℝ≥0∞ :=
  ⨆ x : X, eLpNorm (fun t => f (t,x)) 2 (Sharp.time s)

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {F : SlabField 0 r} {f g : Base → ℝ}

theorem zero_le_length (F : SlabField 0 r) (z : Base) : 0 ≤ H.length F z := Real.sqrt_nonneg _

theorem rayNorm_length (F : SlabField 0 r) : rayNorm s (H.length F) = H.Q F := rfl

theorem rayNorm_add (hf : ContinuousOn f (strip s)) (hg : ContinuousOn g (strip s)) :
    rayNorm s (fun z => f z + g z) ≤ rayNorm s f + rayNorm s g :=
  iSup_le fun x => (eLpNorm_add_le (RayRepresentatives.profile_memLp hf x).1
    (RayRepresentatives.profile_memLp hg x).1 one_le_two).trans
      (add_le_add (le_iSup_of_le x le_rfl) (le_iSup_of_le x le_rfl))

private theorem measured_slab (hf : ContinuousOn f (strip s)) :
    AEStronglyMeasurable f (slab s) := by
  rw [Sharp.slab_closed]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem measured_bulk (hf : ContinuousOn f (strip s)) : AEStronglyMeasurable f H.ν :=
  ((measured_slab hf).mono_ac (withDensity_absolutelyContinuous _ _)).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem ae_strip : ∀ᵐ z ∂H.ν, z ∈ strip s := by
  refine (withDensity_absolutelyContinuous _ _).ae_le
    ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  rw [Sharp.slab_closed]
  exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)

theorem norm_mono (h : ∀ z ∈ strip s, |f z| ≤ |g z|) (p : ℝ≥0∞) :
    eLpNorm f p H.ν ≤ eLpNorm g p H.ν :=
  eLpNorm_mono_ae (H.ae_strip.mono fun z hz => by simpa only [Real.norm_eq_abs] using h z hz)

/-- One factor in the ray norm and the other in the mixed norm. -/
theorem ray_product (hf : ContinuousOn f (strip s)) (hF : Smooth s F) :
    eLpNorm (fun z => f z * H.length F z) 2 H.ν ≤
      ENNReal.ofReal (√K) * (rayNorm s f * H.S F) := by
  refine (H.bulk_upper _).trans (mul_le_mul_right ?_ _)
  rw [← Sharp.xt_two (u := fun z => f z * H.length F z)
    (measured_slab (hf.mul (H.length_continuous hF))),Sharp.xt]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (H.measurable_ray hF).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [enorm_eq_self,enorm_eq_self,mul_comm (rayNorm s f)]
  refine le_trans ?_ (mul_le_mul_right (le_iSup (fun x : X =>
    eLpNorm (fun t => f (t,x)) 2 (Sharp.time s)) x) _)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 (RayRepresentatives.profile_memLp hf x).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [enorm_mul,mul_comm]
  refine mul_le_mul_left ?_ _
  rw [Real.enorm_of_nonneg (show 0 ≤ H.length F (t,x) from Real.sqrt_nonneg _)]
  exact le_iSup₂_of_le t ht le_rfl

/-- The integrated product with one factor in the ray norm. -/
theorem I_product (hf : ContinuousOn f (strip s)) (hg : ContinuousOn g (strip s)) :
    H.I (fun z => f z * g z) ≤
      ENNReal.ofReal (√K * √2) * (rayNorm s f * eLpNorm g 2 H.ν) := by
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_right (H.bulk_lower g) _)
  rw [← Sharp.xt_two (measured_slab hg),Sharp.xt]
  have hm : Measurable (fun x : X => eLpNorm (fun t => g (t,x)) 2 (Sharp.time s)) := by
    simp_rw [Sharp.time,← RayRepresentatives.rayL2_eLpNorm hg]
    exact (RayRepresentatives.continuous_rayL2 H.time.1.le hg).measurable.ennreal_ofReal
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2 hm.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [enorm_eq_self]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (RayRepresentatives.profile_memLp hg x).1 (RayRepresentatives.profile_memLp hf x).1).trans
      (mul_le_mul_left (le_iSup (fun x : X => eLpNorm (fun t => f (t,x)) 2 (Sharp.time s)) x) _)

include H in
/-- The time integral along a ray is at most the ray norm, since `s ≤ 1`. -/
theorem ray_integral (hf : ContinuousOn f (strip s)) {A : ℝ} (hA : 0 ≤ A)
    (h : rayNorm s f ≤ ENNReal.ofReal A) (y : X) : ∫ t in Icc 0 s, f (t,y) ≤ A := by
  have h₁ : eLpNorm (fun _ : ℝ => (1:ℝ)) 2 (Sharp.time s) ≤ 1 := by
    rw [eLpNorm_const' _ (by norm_num) (by simp),enorm_one,one_mul]
    exact ENNReal.rpow_le_one (Sharp.time_range H.time).2 (by positivity)
  have hp := RayRepresentatives.profile_memLp hf y
  have h₂ : ‖∫ t in Icc 0 s, f (t,y)‖ₑ ≤ ENNReal.ofReal A := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    have hs := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hp.1
      (aestronglyMeasurable_const (b := (1:ℝ)) (μ := Sharp.time s))
    refine le_trans (le_of_eq (congrArg (eLpNorm · 1 _) (funext fun t => ?_))) (hs.trans ?_)
    · exact (one_mul _).symm
    · exact (mul_le_mul' h₁ ((le_iSup (fun x : X =>
        eLpNorm (fun t => f (t,x)) 2 (Sharp.time s)) y).trans h)).trans (one_mul _).le
  exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff hA).mp
    (by rwa [← Real.norm_eq_abs,ofReal_norm]))

end Curvature.Optical.PlaneEnergy
