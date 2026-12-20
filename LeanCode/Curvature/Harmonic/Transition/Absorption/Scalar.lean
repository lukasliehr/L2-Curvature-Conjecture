import Curvature.Harmonic.Transition.Estimates
import Curvature.Harmonic.FirstDifference.Interpolation
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Interpolation for one localized transition derivative

In `st:fd019-2:atlas`, Step 3, the support lies inside the open set.
The whole-space inequalities therefore use exactly the two derivative
norms on that set. All mixed pairs in the Hessian are ordered.
-/

open Filter MeasureTheory Set Finset
open scoped ENNReal Real Topology Matrix.Norms.Frobenius ContDiff
noncomputable section

namespace Curvature.Harmonic.Transition.Absorption
open FixedChart (MetricField)
open RicciCoordinates (part coord_regular)
open Sobolev Extension.Ball.Density

variable {V : Set X} {f : Scalar} {A : MetricField}

def gradSize (V : Set X) (f : Scalar) := (eLpNorm (D₁ f) 2 (volume.restrict V)).toReal

def hessSize (V : Set X) (f : Scalar) := (eLpNorm (D₂ f) 2 (volume.restrict V)).toReal

def cost (V : Set X) (f : Scalar) := (eLpNorm f ⊤ (volume.restrict V)).toReal +
  ∑ a, (eLpNorm (part a f) 3 (volume.restrict V)).toReal

theorem cost_nonneg (V : Set X) (f : Scalar) : 0 ≤ cost V f :=
  add_nonneg ENNReal.toReal_nonneg (sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem smooth (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V) (hs : tsupport f ⊆ V) :
    ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ V
  · exact hf.contDiffAt (hV.mem_nhds hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))

theorem part_part (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
    part i (part j f) = fun x => D₂ f x i j :=
  funext fun _ => H_apply hf.contDiffAt (axis i) (axis j)

private theorem hess_eq (hf : ContDiff ℝ ∞ f) : Elliptic.classicalHessian f = D₂ f := by
  funext x
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have hd := (Elliptic.classicalGradient_smooth hf).differentiable (by simp) x
  have he := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (classicalGradient f x) j).comp x hd.hasFDerivAt
  exact (DFunLike.congr_fun he.fderiv (axis i)).symm.trans (H_apply hf.contDiffAt (axis i) (axis j))

private theorem first_support (hs : tsupport f ⊆ V) : Function.support (D₁ f) ⊆ V := by
  apply Function.support_subset_iff'.mpr
  intro x hx
  have he : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
  rw [D₁_germ he]
  exact PiLp.ext fun i => by simp [D₁,first]

private theorem second_support (hs : tsupport f ⊆ V) : Function.support (D₂ f) ⊆ V := by
  apply Function.support_subset_iff'.mpr
  intro x hx
  have he : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h))
  rw [D₂_germ he]
  exact PiLp.ext fun i => PiLp.ext fun j => by simp [D₂,second,first]

theorem principal_bound (hV : IsOpen V) (hA : ContDiffOn ℝ ∞ A V)
    (ha : ∀ x ∈ V, ‖A x - 1‖ ≤ 1/2)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ V) :
    hessSize V f ≤ 2 * (eLpNorm (principal A f) 2 (volume.restrict V)).toReal := by
  have he : principal A f = fun x => InteriorHessian.contract (A x) (D₂ f x) := by
    funext x
    simp only [principal,part_part hf,InteriorHessian.contract,smul_eq_mul]
  rw [he]
  exact InteriorHessian.compact_estimate (Ω := ⟨V,hV⟩) (a := A)
    (fun i j => (coord_regular hA i j).continuousOn.aemeasurable hV.measurableSet)
    ((ae_restrict_mem hV.measurableSet).mono ha) hf hk hs

theorem pointwise (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ V)
    (x : X) : ‖f x‖ ≤ Elliptic.C_X * √(gradSize V f) * √(hessSize V f) := by
  let φ : Homogeneous.Test ℝ := ⟨f,hf,hk,subset_univ _⟩
  have h := Elliptic.Frequency.test_bound φ x
  change ‖f x‖ ≤ Elliptic.C_X * √((eLpNorm (D₁ f) 2 volume).toReal) *
    √((eLpNorm (Elliptic.classicalHessian f) 2 volume).toReal) at h
  rw [hess_eq hf] at h
  rw [gradSize,hessSize,eLpNorm_restrict_eq_of_support_subset (first_support hs),
    eLpNorm_restrict_eq_of_support_subset (second_support hs)]
  exact h

theorem three (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ V)
    (a : Fin 3) :
    (eLpNorm (part a f) 3 (volume.restrict V)).toReal ≤
      √S₃ * √(gradSize V f) * √(hessSize V f) := by
  have hg (p : ℝ≥0∞) : MemLp (D₁ f) p volume :=
    (D₁_continuous hf).memLp_of_hasCompactSupport (D₁_compact hk)
  have ht : MemLp (D₂ f) 2 volume :=
    (D₂_continuous hf).memLp_of_hasCompactSupport (D₂_compact hk)
  have hsix := sobolev_three_smooth ((Elliptic.classicalGradient_smooth hf).of_le (by simp))
    (classicalGradient_compact hk)
  change eLpNorm (D₁ f) 6 volume ≤ ENNReal.ofReal S₃ *
    eLpNorm (Elliptic.classicalHessian f) 2 volume at hsix
  rw [hess_eq hf] at hsix
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht.2.ne) hsix
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal S₃_pos.le] at hb
  have hi (p : ℝ≥0∞) : (eLpNorm (part a f) p (volume.restrict V)).toReal ≤
      (eLpNorm (D₁ f) p volume).toReal :=
    ENNReal.toReal_mono (hg p).2.ne ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_mono fun x => PiLp.norm_apply_le (D₁ f x) a))
  have hm (p : ℝ≥0∞) : MemLp (part a f) p (volume.restrict V) :=
    ((hg p).eval_piLp a).restrict _
  have h := (RicciCoordinates.Difference.three_of_two_six (hm 2) (hm 6)).2
  have h' := Real.le_sqrt_of_sq_le (h.trans
    (mul_le_mul (hi 2) ((hi 6).trans hb) ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  rw [gradSize,hessSize,eLpNorm_restrict_eq_of_support_subset (first_support hs),
    eLpNorm_restrict_eq_of_support_subset (second_support hs)]
  rw [Real.sqrt_mul ENNReal.toReal_nonneg,Real.sqrt_mul S₃_pos.le] at h'
  exact h'.trans_eq (by ring)

def factor : ℝ := Elliptic.C_X + 3 * √S₃

theorem cost_bound (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ V) :
    cost V f ≤ factor * √(gradSize V f) * √(hessSize V f) := by
  have h : (eLpNorm f ⊤ (volume.restrict V)).toReal ≤
      Elliptic.C_X * √(gradSize V f) * √(hessSize V f) := by
    rw [eLpNorm_exponent_top]
    have := Elliptic.C_X_pos
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      (eLpNormEssSup_le_of_ae_bound (.of_forall (pointwise hf hk hs)))
  refine (add_le_add h (sum_le_sum (s := univ) (fun a _ => three hf hk hs a))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,factor]
  push_cast
  ring

end Curvature.Harmonic.Transition.Absorption
