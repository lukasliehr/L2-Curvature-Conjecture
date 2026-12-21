import Curvature.Registration.Prefix.Budgets.Gradient
import Curvature.Registration.Prefix.Budgets.Smooth
import Curvature.Registration.Prefix.JetFlux.Sections
import Curvature.SpatialCap.Cut

/-!
# Fourth-power section norm of the full connection

For `jet:flux`, use the two derivative summands in signed field (5)
on the very same frame. The section bound is obtained on the complete
closed ball before restricting by the past graph.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.JetFlux
open ScalarRegion (projection)

open Family
open ScalarRegion.MetricNorm (euclideanSize)
open Sobolev (classicalGradient)
open Extension.Classical (Choices Setup)
open Angular (Sphere)
open Harmonic (X)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Family.Base W F A)

section Slice
variable {R : UnitSlab true} {ph : Fin 2 → UnitPhase R}

theorem split_gradient (p : R.M) :
    R.arrayLength (R.d R.C.A) p ≤
      R.arrayLength (R.d R.C.spatialA) p + R.arrayLength (R.d R.A₀) p := by
  let U := R.arrayLength (R.d R.C.spatialA) p
  let V := R.arrayLength (R.d R.A₀) p
  have hu : 0 ≤ U := Real.sqrt_nonneg _
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (add_nonneg hu hv)
  have he : R.arrayLength (R.d R.C.A) p ^ 2 = V^2 + U^2 := by
    unfold U V UnitSlab.arrayLength
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    simp only [Fintype.sum_prod_type,Fintype.sum_unique (ι := Unit),← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    rfl
  rw [he]
  nlinarith only [mul_nonneg hu hv]

theorem full_gradient (h : R.SignedBounds ph M η) (t : R.J) :
    R.arraySize (R.d R.C.A) t 2 ≤ ENNReal.ofReal (M * η) := by
  have h₀ : R.MatrixSmooth R.A₀ := fun _ j k => R.C.smooth_A 0 j k
  have hs := (R.spatial_smooth.spatial.cont.comp (continuous_subtype_val (p := fun p => R.τ p = t.val))).aestronglyMeasurable
    (μ := R.μ t)
  have ht := (h₀.spatial.cont.comp (continuous_subtype_val (p := fun p => R.τ p = t.val))).aestronglyMeasurable
    (μ := R.μ t)
  refine (le_trans ?_ (eLpNorm_add_le hs ht (by norm_num : (1:ℝ≥0∞) ≤ 2))).trans
    (le_trans ?_ ((le_iSup R.sliceBudget t).trans h.slice))
  · apply eLpNorm_mono
    intro x
    rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ R.arrayLength _ _ from Real.sqrt_nonneg _)]
    exact (split_gradient (R := R) x.val).trans (Real.le_norm_self _)
  · unfold UnitSlab.sliceBudget
    apply le_add_right
    refine add_le_add ?_ le_rfl
    iterate 5 apply le_add_right
    exact le_add_left le_rfl

end Slice

def coefficientSize (F : FamilyConstants) :=
  ENNReal.ofReal (F.Λ^(1/4:ℝ)) * volume (ball (0:X) F.R₂) ^ (1/3:ℝ) +
    ENNReal.ofReal (√F.Λ) * ENNReal.ofReal (F.Λ^(3/4:ℝ))

def coefficientFactor (F : FamilyConstants) :=
  ENNReal.ofReal (ScalarRegion.Sections.constant ((F.R₁+F.Rin)/2) F.Λ) *
    (ENNReal.ofReal (F.Λ^(5/4:ℝ)) * coefficientSize F)

theorem coefficient_finite (F : FamilyConstants) : coefficientFactor F < ⊤ := by
  have he : volume (ball (0:X) F.R₂) < ⊤ := measure_ball_lt_top
  unfold coefficientFactor coefficientSize
  finiteness

theorem leaf_size (t : I.cap.R.J) {r : ℝ} (hr : r ≤ F.R₂) :
    let V := I.cap.R.leafArray t I.cap.R.C.A
    euclideanSize (ball 0 r) V (fderiv ℝ V) ≤ coefficientSize F * ENNReal.ofReal (M * η) := by
  let R := I.cap.R
  intro V
  have hV : ContDiff ℝ ∞ V := R.leafArray_smooth t _ R.C.smooth_A
  rw [coefficientSize,add_mul,euclideanSize]
  apply add_le_add
  · have hm := (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (2:ℝ≥0∞) ≤ 6)
      (hV.continuous.aestronglyMeasurable (μ := volume.restrict (ball (0:X) r))))
    rw [Measure.restrict_apply_univ,ENNReal.toReal_ofNat,ENNReal.toReal_ofNat,
      show (1 / 2 - 1 / 6 : ℝ) = 1/3 by norm_num] at hm
    have he : eLpNorm V 6 volume =
        eLpNorm (fun x => I.labelLength R.C.A (t.val,x)) 6 volume := by
      rw [← eLpNorm_norm V]
      simp_rw [show ∀ x, ‖V x‖ = I.labelLength R.C.A (t.val,x) from R.leafArray_norm t R.C.A]
    rw [mul_right_comm _ (volume _ ^ (1 / 3 : ℝ))]
    refine hm.trans (mul_le_mul' ?_ (ENNReal.rpow_le_rpow
      (measure_mono (ball_subset_ball hr)) (by norm_num)))
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (he.trans_le
      ((I.euclidean_six t R.C.A).trans (mul_le_mul_right (I.cap.B.bounds.fullA_six t) _)))
  · simp_rw [ScalarRegion.Sections.gradient_eq,eLpNorm_norm]
    have hh : ∀ᵐ x ∂volume.restrict (ball (0:X) r), ‖classicalGradient V x‖ ≤
        √F.Λ * ‖I.labelLength (R.d R.C.A) (t.val,x)‖ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [Real.norm_of_nonneg (show 0 ≤ I.labelLength _ _ from Real.sqrt_nonneg _)]
      exact I.gradient_bound t _ R.C.smooth_A (ball_subset_ball hr hx)
    rw [mul_assoc]
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 2).trans (mul_le_mul_right
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((I.euclidean_two t (R.d R.C.A)).trans
          (mul_le_mul_right (full_gradient I.cap.B.bounds t) _))) _)

end Curvature.Registration.Prefix.JetFlux
