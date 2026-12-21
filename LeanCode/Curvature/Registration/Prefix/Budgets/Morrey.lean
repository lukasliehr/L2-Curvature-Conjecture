import Curvature.Registration.Prefix.Budgets.Gradient
import Curvature.Registration.Prefix.Budgets.NormalVolume
import Curvature.Extension.Classical.Interior.Holder.Jet

/-!
# Uniform ball bounds at every included time

The density comparison contributes the exact factor Λ^(1/4) in
the L⁶ inequality. The weak derivative is the classical gradient
of the smooth array. Morrey's continuous representative agrees with
the given one everywhere in the open ball.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Connection (Mat)
open Sobolev (classicalGradient classicalGradient_continuous HasWeakGradient
  hasWeakDeriv_of_contDiffOn)
open Extension.Classical.Interior.Holder (ballConstant ballConstant_nonneg)
open Harmonic (X)

namespace Prefix

theorem morrey {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : ℝ} (hR : 0 < R) {f : X → E}
    (hf : ContDiff ℝ ∞ f) {x : X} (hx : x ∈ ball (0:X) R)
    {A B : ℝ≥0∞} (ha : A < ⊤) (hb : B < ⊤)
    (hu : eLpNorm f 6 (volume.restrict (ball 0 R)) ≤ A)
    (hd : eLpNorm (classicalGradient f) 6 (volume.restrict (ball 0 R)) ≤ B) :
    ‖f x‖ₑ ≤ ENNReal.ofReal (ballConstant R) * (A+B) := by
  have hc : ContDiff ℝ 1 f := hf.of_le (by simp)
  have h₁ : MemLp f (ENNReal.ofReal 6) (volume.restrict (ball 0 R)) := by
    rw [ENNReal.ofReal_ofNat]
    exact ⟨hf.continuous.aestronglyMeasurable,hu.trans_lt ha⟩
  have h₂ : MemLp (classicalGradient f) (ENNReal.ofReal 6) (volume.restrict (ball 0 R)) := by
    rw [ENNReal.ofReal_ofNat]
    exact ⟨(classicalGradient_continuous hc).aestronglyMeasurable,hd.trans_lt hb⟩
  have hw : HasWeakGradient (Sobolev.BallApprox.domain 0 R) f (classicalGradient f) :=
    ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,fun _ =>
      hasWeakDeriv_of_contDiffOn hc.contDiffOn _⟩
  have hp : (↑(3:ℕ) : ℝ) < 6 := by norm_num
  obtain ⟨_,v,_,_,_,_,_,hm,he,he'⟩ := Sobolev.Morrey.on_ball hp hR h₁ h₂ hw
  have hh := (hm.combined hp he).2
  rw [ENNReal.ofReal_ofNat] at hh
  rw [he' f hf.continuous.continuousOn EventuallyEq.rfl hx]
  have hv := Sobolev.Morrey.unitVolume_pos 3
  refine le_trans (le_iSup₂_of_le x hx le_rfl) (hh.trans ?_)
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (add_le_add hu hd) _

end Prefix

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) (t : I.cap.R.J) {ι : Type*} [Fintype ι]
    (U : ι → I.cap.R.M → Mat)

theorem array_pointwise (hu : ∀ i j k, SmoothScalar (𝓡∂ 4) (fun p => U i p j k))
    {x : X} (hx : x ∈ ball (0:X) F.R₂)
    {a b : ℝ≥0∞} (ha : a < ⊤) (hb : b < ⊤)
    (h₁ : I.cap.R.arraySize U t 6 ≤ a) (h₂ : I.cap.R.arraySize (I.cap.R.d U) t 6 ≤ b) :
    ‖I.labelLength U (t.val,x)‖ₑ ≤ ENNReal.ofReal (ballConstant F.R₂) *
      (ENNReal.ofReal (F.Λ ^ (1/4:ℝ)) * a +
        ENNReal.ofReal √F.Λ * (ENNReal.ofReal (F.Λ ^ (1/4:ℝ)) * b)) := by
  let R := I.cap.R
  let μ := (volume : Measure X).restrict (ball 0 F.R₂)
  have h₀ : 0 < F.R₂ := F.R₂_pos
  have hV : eLpNorm (R.leafArray t U) 6 μ ≤ ENNReal.ofReal (F.Λ ^ (1/4:ℝ)) * a := by
    rw [← eLpNorm_norm]
    simp_rw [R.leafArray_norm]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((I.euclidean_six t U).trans (mul_le_mul_right h₁ _))
  have hD : eLpNorm (classicalGradient (R.leafArray t U)) 6 μ ≤
      ENNReal.ofReal √F.Λ * (ENNReal.ofReal (F.Λ ^ (1/4:ℝ)) * b) := by
    have hh : ∀ᵐ y ∂μ, ‖classicalGradient (R.leafArray t U) y‖ ≤
        √F.Λ * ‖I.labelLength (R.d U) (t.val,y)‖ :=
      (ae_restrict_mem measurableSet_ball).mono fun y hy =>
        (I.gradient_bound t U hu hy).trans
          (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (Real.sqrt_nonneg _))
    exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hh 6).trans (mul_le_mul_right
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        ((I.euclidean_six t (R.d U)).trans (mul_le_mul_right h₂ _))) _)
  have H := Prefix.morrey h₀ (R.leafArray_smooth t U hu) hx
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ha)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)) hV hD
  rw [← ofReal_norm,R.leafArray_norm] at H
  rw [Real.enorm_of_nonneg (show 0 ≤ I.labelLength U (t.val,x) from Real.sqrt_nonneg _)]
  exact H

end Family.Base
end Curvature.Registration
