import Curvature.Cartan.MixedNorms.Measurable
import Curvature.TransportCap.Time

/-!
# Squares of mixed norms

The integral estimates of Lemma `st:fd139-1:ray-product` for a product of a time measure and a label
measure with a density which is bounded above or below. They use the essential bound in time and
the Cauchy-Schwarz inequality for almost every label. No finiteness is assumed.
-/

open Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

section Squares

variable {X Z W : Type*} [MeasurableSpace X] [MeasurableSpace Z] [ENorm W] {μ : Measure X}
    {ζ : Measure Z}

theorem square_norm (f : X → W) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

theorem root_le {x y : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (h : x ^ 2 ≤ ENNReal.ofReal a * y ^ 2) :
    x ≤ ENNReal.ofReal √a * y := by
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg a),
    Real.sq_sqrt ha]
  exact h

theorem essSup_measurable [SFinite μ] {f : X × Z → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun z => essSup (fun x => f (x,z)) μ := by
  refine measurable_of_Ioi fun r => ?_
  have h : MeasurableSet {q : X × Z | r < f q} := measurableSet_lt measurable_const hf
  have he : (fun z => essSup (fun x => f (x,z)) μ) ⁻¹' Ioi r =
      {z | 0 < μ ((fun x => (x,z)) ⁻¹' {q | r < f q})} :=
    Set.ext fun z => Cartan.Mixed.upper_ray μ (fun x => f (x,z)) r
  rw [he]
  exact measurableSet_lt measurable_const (measurable_measure_prodMk_right h)

variable {ρ m w : X × Z → ℝ≥0∞} {U L N : ℝ≥0∞}

/-- The square integral against a bounded density, by the essential bounds in time. -/
theorem time_sup (hU : ∀ z, ∀ᵐ x ∂μ, ρ (x,z) ≤ U) :
    ∫⁻ z, ∫⁻ x, ρ (x,z) * w (x,z) ^ 2 ∂μ ∂ζ ≤
      ∫⁻ z, U * μ univ * essSup (fun x => w (x,z)) μ ^ 2 ∂ζ := by
  refine lintegral_mono fun z => ?_
  calc ∫⁻ x, ρ (x,z) * w (x,z) ^ 2 ∂μ ≤ ∫⁻ _, U * essSup (fun x => w (x,z)) μ ^ 2 ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hU z,ENNReal.ae_le_essSup fun x => w (x,z)] with x h1 h2
        exact mul_le_mul' h1 (pow_le_pow_left' h2 2)
    _ = _ := by rw [lintegral_const]; ring

/-- The product estimate with a factor in `L^∞_z L²_t` and a factor in `L²_z L^∞_t`. -/
theorem product_sup [SFinite μ] (hU : ∀ z, ∀ᵐ x ∂μ, ρ (x,z) ≤ U) (hm : Measurable m)
    (hw : Measurable w) (hN : ∀ᵐ z ∂ζ, ∫⁻ x, m (x,z) ^ 2 ∂μ ≤ N) :
    ∫⁻ z, ∫⁻ x, ρ (x,z) * (m (x,z) * w (x,z)) ^ 2 ∂μ ∂ζ ≤
      U * N * ∫⁻ z, essSup (fun x => w (x,z)) μ ^ 2 ∂ζ := by
  have h (z : Z) : ∫⁻ x, ρ (x,z) * (m (x,z) * w (x,z)) ^ 2 ∂μ ≤
      U * (∫⁻ x, m (x,z) ^ 2 ∂μ) * essSup (fun x => w (x,z)) μ ^ 2 := by
    have hmz : Measurable fun x => m (x,z) ^ 2 := (hm.comp measurable_prodMk_right).pow_const 2
    calc ∫⁻ x, ρ (x,z) * (m (x,z) * w (x,z)) ^ 2 ∂μ
        ≤ ∫⁻ x, (U * essSup (fun x => w (x,z)) μ ^ 2) * m (x,z) ^ 2 ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hU z,ENNReal.ae_le_essSup fun x => w (x,z)] with x h1 h2
          calc ρ (x,z) * (m (x,z) * w (x,z)) ^ 2 = ρ (x,z) * w (x,z) ^ 2 * m (x,z) ^ 2 := by ring
            _ ≤ _ := mul_le_mul' (mul_le_mul' h1 (pow_le_pow_left' h2 2)) le_rfl
      _ = _ := by
          rw [lintegral_const_mul _ hmz]
          ring
  rw [← lintegral_const_mul _ ((essSup_measurable hw).pow_const 2)]
  exact lintegral_mono_ae (hN.mono fun z hz =>
    (h z).trans (mul_le_mul' (mul_le_mul' le_rfl hz) le_rfl))

/-- The Cauchy-Schwarz inequality on the rays. -/
theorem product_one [SFinite μ] (hL : ∀ z, ∀ᵐ x ∂μ, 1 ≤ L * ρ (x,z)) (hm : Measurable m)
    (hw : Measurable w) (hρ : Measurable ρ) (hN : ∀ᵐ z ∂ζ, ∫⁻ x, m (x,z) ^ 2 ∂μ ≤ N) :
    ∫⁻ z, (∫⁻ x, m (x,z) * w (x,z) ∂μ) ^ 2 ∂ζ ≤
      L * N * ∫⁻ z, ∫⁻ x, ρ (x,z) * w (x,z) ^ 2 ∂μ ∂ζ := by
  have hs : Measurable fun q : X × Z => ρ q * w q ^ 2 := hρ.mul (hw.pow_const 2)
  rw [← lintegral_const_mul _ hs.lintegral_prod_left']
  refine lintegral_mono_ae (hN.mono fun z hz => ?_)
  have hmz : Measurable fun x => m (x,z) := hm.comp measurable_prodMk_right
  have hwz : Measurable fun x => w (x,z) := hw.comp measurable_prodMk_right
  have h1 : (∫⁻ x, m (x,z) * w (x,z) ∂μ) ^ 2 ≤
      (∫⁻ x, m (x,z) ^ 2 ∂μ) * ∫⁻ x, w (x,z) ^ 2 ∂μ := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hmz.aemeasurable hwz.aemeasurable
    have h2 := pow_le_pow_left' h 2
    rw [mul_pow] at h2
    refine h2.trans_eq ?_
    simp only [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
  have hsz : Measurable fun x => ρ (x,z) * w (x,z) ^ 2 := hs.comp measurable_prodMk_right
  have h2 : ∫⁻ x, w (x,z) ^ 2 ∂μ ≤ L * ∫⁻ x, ρ (x,z) * w (x,z) ^ 2 ∂μ := by
    rw [← lintegral_const_mul _ hsz]
    refine lintegral_mono_ae ((hL z).mono fun x hx => ?_)
    calc w (x,z) ^ 2 = 1 * w (x,z) ^ 2 := (one_mul _).symm
      _ ≤ L * ρ (x,z) * w (x,z) ^ 2 := mul_le_mul' hx le_rfl
      _ = _ := mul_assoc _ _ _
  calc _ ≤ _ := h1
    _ ≤ N * (L * ∫⁻ x, ρ (x,z) * w (x,z) ^ 2 ∂μ) := mul_le_mul' hz h2
    _ = _ := by ring

end Squares

end Curvature.TransportCap
