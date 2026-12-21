import Curvature.Weighted.Elliptic.Potential.Cutoff

/-!
# Products in exterior coordinates

For Lemma 16.37 (`st:fd016-2:potential`), use the full chart
pointwise bound to pass from the order-zero term in the weighted
norm to the third and eighth powers. The product estimate on the
smaller exterior combines exponents six and three.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real

noncomputable section

namespace Curvature.Weighted.Elliptic.Far

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E} {B R K : ℝ}

def powerCost (B K p : ℝ) :=
  (ENNReal.ofReal K ^ (p-2 : ℝ) * ENNReal.ofReal B ^ 2) ^ p⁻¹

theorem powerCost_finite {p : ℝ} (hp : 2 ≤ p) (B K : ℝ) : powerCost B K p < ⊤ := by
  have hp₀ : 0 < p := by linarith
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp)
      ENNReal.ofReal_ne_top) (by finiteness)).ne

omit [FiniteDimensional ℝ E] in
theorem two (hf : MemWeighted (exterior R) 1 (-3/2) f) :
    eLpNorm f 2 (vol (exterior R)) ≤ weightedNorm (exterior R) 1 (-3/2) f := by
  have he : weightedPartial (exterior R) (-3/2) 0 f = f := by
    funext x; norm_num [weightedPartial,factor,exponent]
  simpa only [he] using hf.partial_le (α := 0) (by simp)

omit [FiniteDimensional ℝ E] in
theorem power (hf : MemWeighted (exterior R) 1 (-3/2) f)
    (hb : weightedNorm (exterior R) 1 (-3/2) f ≤ ENNReal.ofReal B)
    (hK : ∀ x ∈ exterior R, ‖f x‖ ≤ K) {p : ℝ} (hp : 2 ≤ p) :
    eLpNorm f (ENNReal.ofReal p) (vol (exterior R)) ≤ powerCost B K p := by
  have hp₀ : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp₀).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le,one_div]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have he := pow_le_pow_left' ((two hf).trans hb) 2
  rw [eLpNorm_two_sq] at he
  refine le_trans ?_ (mul_le_mul_right he (ENNReal.ofReal K ^ (p-2:ℝ)))
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.mpr hp) ENNReal.ofReal_ne_top).ne]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (exterior R).isOpen.measurableSet] with x hx
  have hh := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hK x hx)) (sub_nonneg.mpr hp)
  rw [ofReal_norm] at hh
  refine le_trans ?_ (mul_le_mul_left hh _)
  rw [← ENNReal.rpow_two,← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp)
    (by norm_num),sub_add_cancel]

def productCost (R B K : ℝ) :=
  sixConstant (-3/2) * (cost R * ENNReal.ofReal B) * powerCost B K 3

theorem productCost_finite (hr : 1 ≤ R) (B K : ℝ) : productCost R B K < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (sixConstant_lt_top _)
    (ENNReal.mul_lt_top (cost_finite hr) ENNReal.ofReal_lt_top))
    (powerCost_finite (by norm_num) _ _)

theorem product (hr : 1 ≤ R) (hf : MemWeighted (exterior R) 1 (-3/2) f)
    (hb : weightedNorm (exterior R) 1 (-3/2) f ≤ ENNReal.ofReal B)
    (hK : ∀ x ∈ exterior R, ‖f x‖ ≤ K) :
    eLpNorm (fun x => weight x * ‖f x‖^2) 2 (vol (exterior (2*R))) ≤ productCost R B K := by
  haveI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hs : (exterior (2*R) : Set X) ⊆ exterior R := fun _ hx =>
    (by linarith : R < 2*R).trans hx
  have hm := hf.1.localL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono_set _ hs)
  have h₃ : eLpNorm (fun x => ‖f x‖) 3 (vol (exterior (2*R))) ≤ powerCost B K 3 := by
    rw [eLpNorm_norm]
    have h := power hf hb hK (by norm_num : (2:ℝ) ≤ 3)
    rw [ENNReal.ofReal_ofNat] at h
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)).trans h
  have h₆ := (six hr hf).trans (mul_le_mul_right (mul_le_mul_right hb _) _)
  refine le_trans ?_ (mul_le_mul' h₆ h₃)
  have he : (fun x => weight x * ‖f x‖^2) =
      (fun x => weight x * ‖f x‖) • (fun x => ‖f x‖) := by
    funext x; simp [sq,mul_assoc]
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 3) hm.norm
    (weight_smooth.continuous.aestronglyMeasurable.mul hm.norm)

omit [FiniteDimensional ℝ E] in
theorem fourth (hf : MemWeighted (exterior R) 1 (-3/2) f)
    (hb : weightedNorm (exterior R) 1 (-3/2) f ≤ ENNReal.ofReal B)
    (hK : ∀ x ∈ exterior R, ‖f x‖ ≤ K) :
    eLpNorm (fun x => ‖f x‖^2) 4 (vol (exterior R)) ≤ powerCost B K 8 ^ 2 := by
  have h := power hf hb hK (by norm_num : (2:ℝ) ≤ 8)
  rw [ENNReal.ofReal_ofNat] at h
  simp_rw [← Real.rpow_two]
  rw [eLpNorm_norm_rpow f (by norm_num : (0:ℝ) < 2),ENNReal.rpow_two,
    ENNReal.ofReal_ofNat,show (4:ℝ≥0∞)*2 = 8 by norm_num]
  exact pow_le_pow_left' h 2

end Curvature.Weighted.Elliptic.Far
