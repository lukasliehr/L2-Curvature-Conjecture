import Curvature.Weighted.Elliptic.Critical.Outer.Pointwise

/-!
# L² bounds for the errors of the exterior product

For Step 3 of Theorem 16.25 (`sc:weighted-elliptic:scalar-critical`),
apply Hölder to the second cutoff derivative and the drift separately.
The original solution occurs in those two products only in L⁶.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic.Outer

open RicciCoordinates (Mat)

theorem secondWeight_continuous (L : ℝ) : Continuous (secondWeight L) :=
  weight_smooth.continuous.mul
    (Extension.Ball.Density.D₂_continuous (outerCut_smooth L)).norm

variable {μ : Measure X}

private theorem holder {f u : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (hu : AEStronglyMeasurable u μ) :
    eLpNorm (f*u) 2 μ ≤ eLpNorm f 3 μ * eLpNorm u 6 μ := by
  haveI : ENNReal.HolderTriple 3 6 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  refine (eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 3) (q := 6) (r := 2)
    hf hu (fun x y : ℝ => x*y) 1 ?_).trans_eq ?_
  · filter_upwards with x; simp [norm_mul]
  · simp

theorem integral_estimate {Λ L : ℝ} {F U J : X → ℝ} {G D : X → X}
    (hΛ : 1 ≤ Λ) (hL : 1 ≤ L) (hμ : μ ≤ volume)
    (hf : AEStronglyMeasurable F μ) (hu : AEStronglyMeasurable U μ)
    (hg : AEStronglyMeasurable G μ) (hd : AEStronglyMeasurable D μ)
    (hb : eLpNorm G 3 μ ≤ 1) (he : ∀ᵐ x ∂μ,
      ‖J x‖ ≤ ‖F x‖ + derivativeCost Λ * ‖D x‖ +
      (ellipticity Λ * (secondWeight L x * ‖U x‖) + firstCost * (‖G x‖ * ‖U x‖))) :
    eLpNorm J 2 μ ≤ eLpNorm F 2 μ + ENNReal.ofReal (derivativeCost Λ) * eLpNorm D 2 μ +
      (ENNReal.ofReal (ellipticity Λ) * secondCost + ENNReal.ofReal firstCost) *
        eLpNorm U 6 μ := by
  let f := fun x => ‖F x‖
  let u := fun x => ‖U x‖
  let d := fun x => ‖D x‖
  let g := fun x => ‖G x‖
  have hs : AEStronglyMeasurable (secondWeight L) μ :=
    (secondWeight_continuous L).aestronglyMeasurable
  have ht := eLpNorm_add_le hf.norm (hd.norm.const_smul (derivativeCost Λ))
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hc := (hs.mul hu.norm).const_smul (ellipticity Λ)
  have hv := (hg.norm.mul hu.norm).const_smul firstCost
  have hw := eLpNorm_add_le hc hv (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have ha := eLpNorm_add_le (hf.norm.add (hd.norm.const_smul (derivativeCost Λ))) (hc.add hv)
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  let a := f + derivativeCost Λ • d + (ellipticity Λ • (secondWeight L * u) + firstCost • (g*u))
  refine (eLpNorm_mono_ae_real (g := a) he).trans (ha.trans ((add_le_add ht hw).trans ?_))
  have h₁ : 0 ≤ ellipticity Λ := mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hΛ)
  have h₂ : 0 ≤ firstCost := mul_nonneg (by norm_num) unitCost_pos.le
  have h₃ : 0 ≤ derivativeCost Λ := by unfold derivativeCost; positivity
  have hy := (holder hs hu.norm).trans (mul_le_mul_left
    ((eLpNorm_mono_measure _ hμ).trans (second_three hL)) _)
  have hz := holder hg.norm hu.norm
  rw [eLpNorm_norm,eLpNorm_norm] at hz
  have hz' := hz.trans (mul_le_of_le_one_left' hb)
  rw [eLpNorm_norm,eLpNorm_const_smul,eLpNorm_norm,eLpNorm_const_smul,eLpNorm_const_smul,
    Real.enorm_of_nonneg h₁,Real.enorm_of_nonneg h₂,Real.enorm_of_nonneg h₃,
    add_mul,mul_assoc]
  rw [eLpNorm_norm] at hy
  exact add_le_add le_rfl (add_le_add (mul_le_mul_right hy _) (mul_le_mul_right hz' _))

end Curvature.Weighted.Elliptic.Outer
