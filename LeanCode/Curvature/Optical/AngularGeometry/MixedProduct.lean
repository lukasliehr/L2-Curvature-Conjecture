import Curvature.Optical.AngularGeometry.MixedNorms

/-!
# A transported product bound

`st:fd116-2:mixed`. For a Borel density `J ≤ M` on the chart `[0,s] × ℝ²` the product of a function
in `L²_y L^∞_t` and a function in `L^∞_y L²_t` belongs to `L²(J dt dy)`, with constant `M^{1/2}`.
The integral is computed by Tonelli with time inside, where the supremum of the first factor is
taken out.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace Curvature.Optical.AngularGeometry

open Sharp (X time slab)

variable {s M : ℝ} {J : ℝ × X → ℝ}

/-- `‖ab‖_{L²(J dt dy)} ≤ M^{1/2} ‖a‖_{L²_y L^∞_t} ‖b‖_{L^∞_y L²_t}` for extended Borel
functions. -/
theorem mixed_product (hJ : ∀ z ∈ Icc 0 s ×ˢ (univ : Set X), J z ≤ M) {a b : ℝ × X → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) :
    ChartNorm.two.eval s J (fun z => a z * b z) ≤
      ENNReal.ofReal M ^ (1/2:ℝ) * (ChartNorm.S.eval s J a * ChartNorm.Q.eval s J b) := by
  have hm : Measurable fun z => (a z * b z) ^ (2:ℝ) := (ha.mul hb).pow_const _
  have h₁ : ∫⁻ z, (a z * b z) ^ (2:ℝ) ∂weighted s J ≤
      ENNReal.ofReal M * ∫⁻ z, (a z * b z) ^ (2:ℝ) ∂slab s := by
    have hw : weighted s J ≤ ENNReal.ofReal M • slab s := by
      rw [weighted,← withDensity_const]
      exact withDensity_mono (ChartNorm.ae_chart fun z hz => ENNReal.ofReal_le_ofReal (hJ z hz))
    calc ∫⁻ z, (a z * b z) ^ (2:ℝ) ∂weighted s J
        ≤ ∫⁻ z, (a z * b z) ^ (2:ℝ) ∂(ENNReal.ofReal M • slab s) := lintegral_mono' hw le_rfl
      _ = _ := lintegral_smul_measure _ _
  have h₂ (y : X) : ∫⁻ t, (a (t,y) * b (t,y)) ^ (2:ℝ) ∂time s ≤
      timeSup s a y ^ (2:ℝ) * timeSquare s b y ^ (2:ℝ) := by
    have hb' : Measurable fun t => b (t,y) ^ (2:ℝ) := (hb.comp measurable_prodMk_right).pow_const _
    calc ∫⁻ t, (a (t,y) * b (t,y)) ^ (2:ℝ) ∂time s
        ≤ ∫⁻ t, timeSup s a y ^ (2:ℝ) * b (t,y) ^ (2:ℝ) ∂time s := by
          refine lintegral_mono_ae ?_
          filter_upwards [ENNReal.ae_le_essSup fun t => a (t,y)] with t ht
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          exact mul_le_mul_left (ENNReal.rpow_le_rpow ht (by norm_num)) _
      _ = timeSup s a y ^ (2:ℝ) * ∫⁻ t, b (t,y) ^ (2:ℝ) ∂time s := lintegral_const_mul _ hb'
      _ = _ := by rw [timeSquare,← ENNReal.rpow_mul]; norm_num
  have h₃ : ∫⁻ z, (a z * b z) ^ (2:ℝ) ∂slab s ≤
      (∫⁻ y, timeSup s a y ^ (2:ℝ)) * ChartNorm.Q.eval s J b ^ (2:ℝ) := by
    calc ∫⁻ z, (a z * b z) ^ (2:ℝ) ∂slab s
        = ∫⁻ y, ∫⁻ t, (a (t,y) * b (t,y)) ^ (2:ℝ) ∂time s := lintegral_prod_symm _ hm.aemeasurable
      _ ≤ ∫⁻ y, timeSup s a y ^ (2:ℝ) * ChartNorm.Q.eval s J b ^ (2:ℝ) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ENNReal.ae_le_essSup (μ := volume) (timeSquare s b)] with y hy
          exact (h₂ y).trans (mul_le_mul_right (ENNReal.rpow_le_rpow hy (by norm_num)) _)
      _ = _ := lintegral_mul_const _ ((measurable_timeSup ha).pow_const _)
  have h := ENNReal.rpow_le_rpow (h₁.trans (mul_le_mul_right h₃ _)) (by norm_num : (0:ℝ) ≤ 1/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul (ChartNorm.Q.eval s J b)] at h
  norm_num at h
  simpa [ChartNorm.eval] using h

/-- The product of nonnegative Borel functions with finite mixed norms belongs to
`L²(J dt dy)`. -/
theorem mixed_product_memLp (hJ : ∀ z ∈ Icc 0 s ×ˢ (univ : Set X), J z ≤ M) {a b : ℝ × X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hS : ChartNorm.S.eval s J (fun z => ‖a z‖ₑ) < ⊤)
    (hQ : ChartNorm.Q.eval s J (fun z => ‖b z‖ₑ) < ⊤) :
    MemLp (fun z => a z * b z) 2 (weighted s J) ∧
      eLpNorm (fun z => a z * b z) 2 (weighted s J) ≤ ENNReal.ofReal M ^ (1/2:ℝ) *
        (ChartNorm.S.eval s J (fun z => ‖a z‖ₑ) * ChartNorm.Q.eval s J fun z => ‖b z‖ₑ) := by
  have h := mixed_product hJ ha.enorm hb.enorm
  have he : ChartNorm.two.eval s J (fun z => ‖a z‖ₑ * ‖b z‖ₑ) =
      eLpNorm (fun z => a z * b z) 2 (weighted s J) := by
    simp only [ChartNorm.eval,power_two,← enorm_mul]
    exact eLpNorm_enorm _
  rw [he] at h
  refine ⟨⟨(ha.mul hb).aestronglyMeasurable,h.trans_lt ?_⟩,h⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.mul_lt_top hS hQ)

end Curvature.Optical.AngularGeometry
