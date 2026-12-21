import Curvature.Registration.TiltedK.Moments

/-!
# Vertical fourth-norm increments

Lemma 32.27 (`st:fd034-2:boost-improvement`), Step 3. Work on one
fixed spatial ball for the entire time segment. Two applications of
Cauchy–Schwarz give the factor equal to the cube of the time length,
without division by that length.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real

noncomputable section

namespace Curvature.Registration.BoostImprovement

open Harmonic (X)

variable {a b : ℝ}

private theorem integral_sq {u : ℝ → ℝ} (hab : a ≤ b) (hu : ContinuousOn u (Icc a b)) :
    (∫ s in Icc a b, u s)^2 ≤ (b-a) * ∫ s in Icc a b, u s ^ 2 := by
  let μ := volume.restrict (Icc a b)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hm : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq (hu.aestronglyMeasurable measurableSet_Icc)).mpr
      ((hu.pow 2).integrableOn_compact isCompact_Icc)
  have he := (Parabolic.integral_cauchy_schwarz
    (memLp_const (μ := μ) (p := 2) (1:ℝ)) hm).2
  simp only [Real.norm_eq_abs,abs_one,one_mul,one_pow,sq_abs] at he
  have hx := (abs_integral_le_integral_abs (μ := μ) (f := u)).trans he
  have hi : (∫ _ : ℝ, (1:ℝ) ∂μ) = b-a := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul,mul_one]
  rw [hi] at hx
  have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hx
  rw [sq_abs,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hh
  exact hh

theorem vertical_fourth {u v : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (h₀ : u b = 0)
    (hd : ∀ s ∈ Ioo a b, ∃ d : ℝ, HasDerivAt u d s ∧ |d| ≤ v s) :
    u a ^ 4 ≤ (b-a)^3 * ∫ s in Icc a b, v s ^ 4 := by
  have hh : ‖u b - u a‖ ≤ ∫ s in a..b, v s := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hab hu
      (fun s h => ?_) (.of_forall fun s h => ?_) (hv.intervalIntegrable_of_Icc hab)
    · obtain ⟨_,h',_⟩ := hd _ h
      exact h'.differentiableAt.differentiableWithinAt
    · obtain ⟨_,h',hb⟩ := hd _ h
      rwa [h'.deriv,Real.norm_eq_abs]
  rw [h₀,zero_sub,norm_neg,Real.norm_eq_abs,intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc] at hh
  have h₁ := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hh)).mpr hh
  rw [sq_abs] at h₁
  have h₂ := h₁.trans (integral_sq hab hv)
  have h₃ := integral_sq hab (hv.pow 2)
  change (∫ s in Icc a b, v s ^ 2)^2 ≤ (b-a) * ∫ s in Icc a b, (v s ^ 2)^2 at h₃
  simp only [← pow_mul,show (2:ℕ)*2 = 4 from rfl] at h₃
  calc
    _ = (u a ^ 2)^2 := by ring
    _ ≤ ((b-a) * ∫ s in Icc a b, v s ^ 2)^2 :=
      (sq_le_sq₀ (sq_nonneg _) ((sq_nonneg _).trans h₂)).mpr h₂
    _ ≤ (b-a)^2 * ((b-a) * ∫ s in Icc a b, v s ^ 4) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
    _ = _ := by ring

/-- A slice bound uniform on the closed interval, including its initial
point, controls the entire starting slice. -/
theorem vertical_bound {r C : ℝ} {u v : ℝ × X → ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hu : ContinuousOn u (Icc a b ×ˢ ball (0:X) r))
    (hv : ContinuousOn v (Icc a b ×ˢ ball (0:X) r))
    (h₀ : ∀ x ∈ ball (0:X) r, u (b,x) = 0)
    (hd : ∀ x ∈ ball (0:X) r, ∀ s ∈ Ioo a b, ∃ d : ℝ,
      HasDerivAt (fun t => u (t,x)) d s ∧ |d| ≤ v (s,x))
    (hs : ∀ t ∈ Icc a b, MemLp (fun x => v (t,x)) 4 (volume.restrict (ball (0:X) r)) ∧
      lpNorm (fun x => v (t,x)) 4 (volume.restrict (ball (0:X) r)) ≤ C) :
    MemLp (fun x => u (a,x)) 4 (volume.restrict (ball (0:X) r)) ∧
      lpNorm (fun x => u (a,x)) 4 (volume.restrict (ball (0:X) r)) ≤ (b-a)*C := by
  let μ := volume.restrict (ball (0:X) r)
  let ν := volume.restrict (Icc a b)
  let f (z : ℝ × X) := v z ^ 4
  have hm : AEStronglyMeasurable f (ν.prod μ) := by
    rw [show ν.prod μ = volume.restrict (Icc a b ×ˢ ball (0:X) r) from
      Measure.prod_restrict _ _]
    exact (hv.pow 4).aestronglyMeasurable (measurableSet_Icc.prod measurableSet_ball)
  have hh (t) (ht : t ∈ Icc a b) : (∫ x, f (t,x) ∂μ) ≤ C^4 := by
    rw [← TiltedK.fourth_power (hs t ht).1]
    exact pow_le_pow_left₀ lpNorm_nonneg (hs t ht).2 _
  have hi : Integrable f (ν.prod μ) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨(ae_restrict_mem measurableSet_Icc).mono fun t ht =>
      TiltedK.fourth_integrable (hs t ht).1,?_⟩
    refine (integrableOn_const (μ := volume) (C := C^4)
      (isCompact_Icc (a := a) (b := b)).measure_lt_top.ne).mono'
        hm.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hn (x : X) : 0 ≤ f (t,x) := by unfold f; positivity
    simpa only [Real.norm_of_nonneg (hn _),Real.norm_of_nonneg (integral_nonneg hn)] using hh t ht
  have hint : (∫ x, ∫ s, f (s,x) ∂ν ∂μ) ≤ (b-a) * C^4 := by
    rw [← integral_prod_symm f hi,integral_prod f hi]
    refine (integral_mono_ae hi.integral_prod_left
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      ((ae_restrict_mem measurableSet_Icc).mono hh)).trans_eq ?_
    rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]
  have hcomp : ∀ᵐ x ∂μ, u (a,x)^4 ≤ (b-a)^3 * ∫ s, f (s,x) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hc : ContinuousOn (fun s : ℝ => (s,x)) (Icc a b) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hmap : MapsTo (fun s => (s,x)) (Icc a b) (Icc a b ×ˢ ball (0:X) r) :=
      fun _ h => ⟨h,hx⟩
    exact vertical_fourth hab (hu.comp hc hmap) (hv.comp hc hmap) (h₀ _ hx) (hd _ hx)
  have hua : ContinuousOn (fun x => u (a,x)) (ball (0:X) r) :=
    hu.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨left_mem_Icc.mpr hab,hx⟩)
  have hui : Integrable (fun x => u (a,x)^4) μ := by
    refine (hi.integral_prod_right.const_mul ((b-a)^3)).mono'
      ((hua.pow 4).aestronglyMeasurable measurableSet_ball) ?_
    filter_upwards [hcomp] with x hx
    rwa [Real.norm_of_nonneg (show 0 ≤ u (a,x)^4 by positivity)]
  have hu₄ : MemLp (fun x => u (a,x)) 4 μ := by
    apply (integrable_norm_rpow_iff (hua.aestronglyMeasurable measurableSet_ball)
      (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num)).mp
    refine hui.congr (.of_forall fun x => ?_)
    symm
    dsimp only
    rw [Real.norm_eq_abs,show (4:ℝ≥0∞).toReal = ↑(4:ℕ) by norm_num,Real.rpow_natCast,
      ← abs_pow,abs_of_nonneg (by positivity)]
  refine ⟨hu₄,?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg (sub_nonneg.mpr hab) hC)
  have he := integral_mono_ae hui (hi.integral_prod_right.const_mul ((b-a)^3)) hcomp
  rw [integral_const_mul] at he
  rw [TiltedK.fourth_power hu₄]
  exact he.trans ((mul_le_mul_of_nonneg_left hint (pow_nonneg (sub_nonneg.mpr hab) _)).trans_eq
    (by ring))

end Curvature.Registration.BoostImprovement
