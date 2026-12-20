import Curvature.Elliptic.DifferenceQuotient.Interior

/-!
# Scale independent kernel estimate for the divergence commutator

Part 3, Lemma 11.30, `st:cz-b:difference-quotient`, Step 1.
We allow a factor of d on both terms. The estimate is used only
to pass from smooth compact fields to L² by density.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Distributions Topology ENNReal

noncomputable section

namespace Curvature.Elliptic.DifferenceQuotient
open Sobolev

variable {d : ℕ} {Ω : Opens (Domain d)} {K A : Set (Domain d)} {x : Domain d}
    {q : Domain d → Coefficient d} {G : Domain d → Domain d}
    (ρ : Mollifier (Domain d)) {ε : ℝ} (hε : 0 < ε)

def majorant (z : Domain d) : ℝ := ρ.density z + ‖z‖ * ‖fderiv ℝ ρ.density z‖

theorem majorant_nonneg (z : Domain d) : 0 ≤ majorant ρ z :=
  add_nonneg (ρ.nonneg z) (by positivity)

theorem majorant_continuous : Continuous (majorant ρ) :=
  ρ.smooth.continuous.add (continuous_norm.mul (ρ.smooth.continuous_fderiv (by simp)).norm)

theorem majorant_compact : HasCompactSupport (majorant ρ) :=
  ρ.compact.add ((ρ.compact.fderiv ℝ).norm.mul_left)

theorem majorant_integrable : Integrable (majorant ρ) :=
  (majorant_continuous ρ).integrable_of_hasCompactSupport (majorant_compact ρ)

theorem majorant_dilate (z : Domain d) :
    majorant (ρ.dilate hε) z =
      (ε ^ Module.finrank ℝ (Domain d))⁻¹ * majorant ρ (ε⁻¹ • z) := by
  let c := (ε ^ Module.finrank ℝ (Domain d))⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hd : fderiv ℝ (ρ.dilate hε).density z =
      (c * ε⁻¹) • (fderiv ℝ ρ.density (ε⁻¹ • z)) := by
    have hh := (((ρ.smooth.differentiable (by simp)) (ε⁻¹ • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul ε⁻¹)).const_mul c
    refine hh.fderiv.trans ?_
    ext v
    simp [mul_assoc]
  unfold majorant
  rw [hd, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
    Real.norm_of_nonneg (mul_nonneg hc.le (inv_nonneg.mpr hε.le))]
  change c * ρ.density (ε⁻¹ • z) + _ = c * _
  ring

theorem majorant_mass :
    eLpNorm (majorant (ρ.dilate hε)) 1 volume = eLpNorm (majorant ρ) 1 volume := by
  have he (σ : Mollifier (Domain d)) :
      eLpNorm (majorant σ) 1 volume = ENNReal.ofReal (∫ y, majorant σ y) := by
    rw [eLpNorm_one_eq_lintegral_enorm, ofReal_integral_eq_lintegral_ofReal
      (majorant_integrable σ) (.of_forall (majorant_nonneg σ))]
    exact lintegral_congr_ae (.of_forall fun y => Real.enorm_eq_ofReal (majorant_nonneg σ y))
  rw [he, he]
  simp_rw [majorant_dilate ρ hε]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (majorant ρ) hε.le,
    smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

def average (k f : Domain d → ℝ) (x : Domain d) := ∫ y, k (x-y) * f y

theorem average_bound {k f : Domain d → ℝ} (hk : Integrable k) (hf : MemLp f 2) :
    eLpNorm (average k f) 2 volume ≤ eLpNorm k 1 volume * eLpNorm f 2 volume := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let F := fun p : Domain d × Domain d => k p.2 * f (p.1-p.2)
  have he : Fourier.mixedSize volume volume 2 F = eLpNorm k 1 volume * eLpNorm f 2 volume := by
    unfold Fourier.mixedSize
    have ht (y : Domain d) :
        (∫⁻ x, ‖F (x,y)‖ₑ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) =
          ‖k y‖ₑ * eLpNorm f 2 volume := by
      have H := eLpNorm_const_smul (k y) (f ∘ (fun x => x - y)) 2 volume
      rw [eLpNorm_comp_measurePreserving hf.1 (measurePreserving_sub_right volume y)] at H
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)] at H
      exact H
    simp_rw [ht]
    rw [lintegral_mul_const'' _ hk.aestronglyMeasurable.enorm,eLpNorm_one_eq_lintegral_enorm]
  have hm : AEStronglyMeasurable F (volume.prod volume) :=
    hk.aestronglyMeasurable.convolution_integrand B hf.1
  have hfin := he.trans_lt (ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hk).2 hf.2)
  have h := Fourier.mixed_integral (p := 2) (by norm_num) (by simp) hm hfin
  have ha : average k f = (fun x => ∫ y, F (x,y)) :=
    convolution_flip B (μ := volume) (f := k) (g := f)
  rw [ha]
  exact h.2.2.2.2.2.1.trans (h.2.2.2.2.2.2.1.trans_eq he)

end Curvature.Elliptic.DifferenceQuotient
