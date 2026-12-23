import Curvature.Aggregation.ScalarSmoothing.Kernel
import Curvature.Strichartz.Maximal

/-!
# The average on one slice

For Lemma `opt:physical`. On a slice let `g` be continuous with compact support. The transform of
the average is `m(rξ)ĝ(ξ)` with `m = φ̂`, by Fubini and translation. The average is pointwise at
most a constant of `φ` times the centred maximal function of `g`, by substitution in the integral
over the ball of radius `2r`.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ContDiff Topology ENNReal RealInnerProductSpace
noncomputable section

namespace Curvature.Aggregation.ScalarSmoothing

open Angular (Space)

namespace Kernel

variable (K : Kernel) {g : Space → ℂ} {r : ℝ}

/-- The multiplier `m = φ̂` of the averages. -/
def multiplier (ξ : Space) : ℂ := 𝓕 (fun z => (K.φ z : ℂ)) ξ

theorem multiplier_eq (ξ : Space) :
    K.multiplier ξ = ∫ z, K.φ z • (Real.fourierChar (-⟪z,ξ⟫) : ℂ) := by
  rw [multiplier,Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Circle.smul_def,smul_eq_mul,Complex.real_smul]
  ring

theorem slice_joint (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable fun q : Space × Space => K.φ q.2 • g (q.1 - r • q.2) := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : Space)
  have hφ := K.smooth.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro
    ((isCompact_closedBall (0 : Space) (R + |r|)).prod (isCompact_closedBall (0 : Space) 1))
    fun q hq => ?_)
  by_cases h₂ : ‖q.2‖ ≤ 1
  · have h₁ : R + |r| < ‖q.1‖ := by
      by_contra h
      exact hq ⟨by simpa using h,by simpa using h₂⟩
    have h₃ : ‖r • q.2‖ ≤ |r| := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg r) h₂
    have h₄ : g (q.1 - r • q.2) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have h₅ := mem_closedBall_zero_iff.mp (hR h)
      linarith [norm_sub_norm_le q.1 (r • q.2)]
    rw [h₄,smul_zero]
  · rw [K.support _ (not_le.mp h₂),zero_smul]

/-- `ĝ_r(ξ) = m(rξ) ĝ(ξ)` for the average at length `r`. -/
theorem fourier_slice (hg : Continuous g) (hc : HasCompactSupport g) (ξ : Space) :
    𝓕 (K.slice r g) ξ = K.multiplier (r • ξ) * 𝓕 g ξ := by
  have hj := K.slice_joint (r := r) hg hc
  have hc' : Continuous fun q : Space × Space => (Real.fourierChar (-⟪q.1,ξ⟫) : ℂ) := by
    fun_prop
  have hi : Integrable (Function.uncurry fun x z : Space =>
      (Real.fourierChar (-⟪x,ξ⟫) : ℂ) * (K.φ z • g (x - r • z))) := by
    refine hj.bdd_mul (c := 1) hc'.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    exact (Circle.norm_coe _).le
  have h₁ : 𝓕 (K.slice r g) ξ =
      ∫ x, ∫ z, (Real.fourierChar (-⟪x,ξ⟫) : ℂ) * (K.φ z • g (x - r • z)) :=
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [Circle.smul_def,smul_eq_mul]
      exact (integral_const_mul _ _).symm)
  have h₂ (z : Space) : ∫ x, (Real.fourierChar (-⟪x,ξ⟫) : ℂ) * (K.φ z • g (x - r • z)) =
      K.φ z • (Real.fourierChar (-⟪z,r • ξ⟫) : ℂ) * 𝓕 g ξ := by
    rw [← integral_sub_right_eq_self (μ := volume) (fun x => (Real.fourierChar (-⟪x,ξ⟫) : ℂ) *
      (K.φ z • g (x - r • z))) (-(r • z)),Real.fourier_eq,← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have he : -⟪x + r • z,ξ⟫ = -⟪z,r • ξ⟫ + -⟪x,ξ⟫ := by
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_right]
      ring
    simp only [sub_neg_eq_add,add_sub_cancel_right,Circle.smul_def,smul_eq_mul,Complex.real_smul]
    rw [he,AddChar.map_add_eq_mul,Circle.coe_mul]
    ring
  rw [h₁,integral_integral_swap hi,integral_congr_ae (Eventually.of_forall h₂),
    integral_mul_const,← multiplier_eq]

/-! ### The maximal function -/

/-- The constant `sup φ · |B(0,2)|`. -/
def maximalFactor : ℝ := (⨆ z, ‖K.φ z‖) * volume.real (ball (0 : Space) 2)

theorem φ_le (z : Space) : ‖K.φ z‖ ≤ ⨆ z, ‖K.φ z‖ := by
  obtain ⟨C,hC⟩ := K.compact.exists_bound_of_continuous K.smooth.continuous
  exact le_ciSup ⟨C,by rintro _ ⟨y,rfl⟩; exact hC y⟩ z

theorem maximalFactor_nonneg : 0 ≤ K.maximalFactor :=
  mul_nonneg ((norm_nonneg _).trans (K.φ_le 0)) measureReal_nonneg

/-- The average is at most a constant of `φ` times the centred maximal function. -/
theorem slice_le_maximal (hg : Continuous g) (hr : 0 < r) (x : Space) :
    ‖K.slice r g x‖ₑ ≤ ENNReal.ofReal K.maximalFactor * Strichartz.maximal g x := by
  set B : ℝ := ⨆ z, ‖K.φ z‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (K.φ_le 0)
  have hm : Measurable fun y : Space => ‖g y‖ₑ := hg.enorm.measurable
  have hs : Measurable fun z : Space => x - r • z := by fun_prop
  have hmap : (volume : Measure Space).map (fun z => x - r • z) =
      ENNReal.ofReal (r ^ 3)⁻¹ • volume := by
    have h₁ : (fun z : Space => x - r • z) = (fun z => x - z) ∘ (r • ·) := rfl
    rw [h₁,← Measure.map_map (by fun_prop) (by fun_prop),Measure.map_addHaar_smul _ hr.ne',
      Measure.map_smul,(Measure.measurePreserving_sub_left volume x).map_eq,
      finrank_euclideanSpace_fin,abs_of_pos (by positivity)]
  have hball : volume (ball x (2 * r)) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Space) 2) := by
    rw [mul_comm 2 r,Measure.addHaar_ball_mul volume x hr.le 2,finrank_euclideanSpace_fin]
  calc ‖K.slice r g x‖ₑ ≤ ∫⁻ z, ‖K.φ z • g (x - r • z)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, ENNReal.ofReal B * (ball x (2 * r)).indicator (fun y => ‖g y‖ₑ) (x - r • z) := by
      refine lintegral_mono fun z => ?_
      rw [enorm_smul]
      by_cases hz : ‖z‖ ≤ 1
      · have h : x - r • z ∈ ball x (2 * r) := by
          rw [mem_ball_iff_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
          nlinarith
        rw [indicator_of_mem h]
        refine mul_le_mul_left ?_ _
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (K.φ_le z)
      · rw [K.support z (not_le.mp hz),enorm_zero,zero_mul]
        exact zero_le
    _ = ENNReal.ofReal B * (ENNReal.ofReal (r ^ 3)⁻¹ * ∫⁻ y in ball x (2 * r), ‖g y‖ₑ) := by
      have hi := hm.indicator (measurableSet_ball (x := x) (ε := 2 * r))
      have h₁ : ∫⁻ z, (ball x (2 * r)).indicator (fun y => ‖g y‖ₑ) (x - r • z) =
          ENNReal.ofReal (r ^ 3)⁻¹ * ∫⁻ y in ball x (2 * r), ‖g y‖ₑ := by
        rw [← lintegral_map hi hs,hmap,lintegral_smul_measure,
          lintegral_indicator measurableSet_ball,smul_eq_mul]
      rw [← h₁]
      exact lintegral_const_mul _ (hi.comp hs)
    _ ≤ ENNReal.ofReal B * (ENNReal.ofReal (r ^ 3)⁻¹ *
        (Strichartz.maximal g x * volume (ball x (2 * r)))) := by
      gcongr
      exact Strichartz.on_ball g (by positivity) x
    _ = ENNReal.ofReal K.maximalFactor * Strichartz.maximal g x := by
      have h₁ : ENNReal.ofReal (r ^ 3)⁻¹ * ENNReal.ofReal (r ^ 3) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]
      have h₂ : ENNReal.ofReal K.maximalFactor =
          ENNReal.ofReal B * volume (ball (0 : Space) 2) := by
        rw [maximalFactor,ENNReal.ofReal_mul hB,ofReal_measureReal measure_ball_lt_top.ne]
      rw [hball,h₂]
      calc _ = ENNReal.ofReal B * volume (ball (0 : Space) 2) * Strichartz.maximal g x *
            (ENNReal.ofReal (r ^ 3)⁻¹ * ENNReal.ofReal (r ^ 3)) := by ring
        _ = _ := by rw [h₁,mul_one]

end Kernel

end Curvature.Aggregation.ScalarSmoothing
