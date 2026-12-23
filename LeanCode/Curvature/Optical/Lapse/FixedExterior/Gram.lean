import Curvature.Angular.Schur
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The square of an integral operator

Input for `st:x3-133:spatial-exterior`. The square of the `L²` norm of `∫ b(x,y) h(y) dν(y)` is
the quadratic form of the Gram kernel `∫ conj b(x,y) b(x,y') dμ(x)`. If the columns of `b` are
bounded in `L²(μ)`, all three integrals may be interchanged, and a majorant of the Gram kernel with
bounded row and column integrals bounds the operator by Schur's test.
-/

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Curvature.Optical.Lapse.FixedExterior

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

theorem square_lintegral {E : Type*} [NormedAddCommGroup E] (f : X → E) (μ : Measure X) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] using h

/-- The Cauchy–Schwarz inequality for the product of the lengths. -/
theorem schwarz {f g : X → ℂ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (φ := f) (f := g) hg hf
  rw [eLpNorm_one_eq_lintegral_enorm] at h
  simpa only [Pi.smul_apply', smul_eq_mul, enorm_mul] using h

/-- The Gram kernel bound. The columns are bounded in `L²(μ)` by `A`, the Gram kernel by `M`, and
the row and column integrals of `M` by `B`. -/
theorem gram_bound [SFinite μ] [IsFiniteMeasure ν] {b : X → Y → ℂ}
    (hb : AEStronglyMeasurable (fun t : X × Y => b t.1 t.2) (μ.prod ν)) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hc : ∀ᵐ y ∂ν, eLpNorm (fun x => b x y) 2 μ ≤ A) {M : Y × Y → ℝ≥0∞} (hM : Measurable M)
    (hk : ∀ᵐ z ∂ν.prod ν, ‖∫ x, conj (b x z.1) * b x z.2 ∂μ‖ₑ ≤ M z) {B : ℝ≥0∞}
    (hr : ∀ᵐ y ∂ν, ∫⁻ y', M (y,y') ∂ν ≤ B) (hs : ∀ᵐ y' ∂ν, ∫⁻ y, M (y,y') ∂ν ≤ B)
    {h : Y → ℂ} (hh : MemLp h 2 ν) :
    eLpNorm (fun x => ∫ y, b x y * h y ∂ν) 2 μ ^ 2 ≤ B * eLpNorm h 2 ν ^ 2 := by
  let G : X × (Y × Y) → ℂ := fun t =>
    conj (b t.1 t.2.1 * h t.2.1) * (b t.1 t.2.2 * h t.2.2)
  have hi : Integrable h ν := hh.integrable one_le_two
  have h1 : Measure.QuasiMeasurePreserving (fun t : X × (Y × Y) => (t.1,t.2.1))
      (μ.prod (ν.prod ν)) (μ.prod ν) :=
    QuasiMeasurePreserving.prodMap (.id μ) Measure.quasiMeasurePreserving_fst
  have h2 : Measure.QuasiMeasurePreserving (fun t : X × (Y × Y) => (t.1,t.2.2))
      (μ.prod (ν.prod ν)) (μ.prod ν) :=
    QuasiMeasurePreserving.prodMap (.id μ) Measure.quasiMeasurePreserving_snd
  have hw : AEStronglyMeasurable (fun t : X × Y => b t.1 t.2 * h t.2) (μ.prod ν) :=
    hb.mul hh.1.comp_snd
  have hG : AEStronglyMeasurable G (μ.prod (ν.prod ν)) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable
      (hw.comp_quasiMeasurePreserving h1)).mul (hw.comp_quasiMeasurePreserving h2)
  have hcol : ∀ᵐ y ∂ν, AEStronglyMeasurable (fun x => b x y) μ ∧
      eLpNorm (fun x => b x y) 2 μ ≤ A := by
    filter_upwards [hc,hb.prod_swap.prodMk_left] with y h1 h2
    exact ⟨h2,h1⟩
  have hGi : Integrable G (μ.prod (ν.prod ν)) := by
    refine ⟨hG,?_⟩
    rw [HasFiniteIntegral,lintegral_prod_symm _ hG.enorm]
    calc _ ≤ ∫⁻ z : Y × Y, A * A * (‖h z.1‖ₑ * ‖h z.2‖ₑ) ∂ν.prod ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcol,
            Measure.quasiMeasurePreserving_snd.ae hcol] with z h1 h2
          calc ∫⁻ x, ‖G (x,z)‖ₑ ∂μ =
                ∫⁻ x, (‖b x z.1‖ₑ * ‖b x z.2‖ₑ) * (‖h z.1‖ₑ * ‖h z.2‖ₑ) ∂μ := by
                refine lintegral_congr fun x => ?_
                simp only [G,enorm_mul,RCLike.enorm_conj]
                ring
            _ = (∫⁻ x, ‖b x z.1‖ₑ * ‖b x z.2‖ₑ ∂μ) * (‖h z.1‖ₑ * ‖h z.2‖ₑ) :=
              lintegral_mul_const'' _ (h1.1.enorm.mul h2.1.enorm)
            _ ≤ _ := by
              gcongr
              exact (schwarz h1.1 h2.1).trans (mul_le_mul' h1.2 h2.2)
      _ < ⊤ := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hA hA),
            lintegral_prod_mul hh.1.enorm hh.1.enorm]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hA.lt_top hA.lt_top)
            (ENNReal.mul_lt_top hi.2 hi.2)
  let F : X → ℂ := fun x => ∫ y, b x y * h y ∂ν
  have hF (x : X) : ∫ z, G (x,z) ∂ν.prod ν = ((‖F x‖^2:ℝ):ℂ) := by
    have h3 : ∫ z, G (x,z) ∂ν.prod ν = (∫ y, conj (b x y * h y) ∂ν) * ∫ y, b x y * h y ∂ν :=
      integral_prod_mul (fun y => conj (b x y * h y)) fun y => b x y * h y
    rw [h3,integral_conj,Complex.conj_mul',Complex.ofReal_pow]
  have hI : Integrable (fun x => ‖F x‖^2) μ := by
    have h3 := hGi.integral_prod_left
    simp only [hF] at h3
    exact (integrable_congr (.of_forall fun x => Complex.ofReal_re _)).mp h3.re
  have hT : ∫ x, ((‖F x‖^2:ℝ):ℂ) ∂μ = ∫ z : Y × Y, (conj (h z.1) * h z.2) *
      ∫ x, conj (b x z.1) * b x z.2 ∂μ ∂ν.prod ν := by
    calc _ = ∫ x, ∫ z, G (x,z) ∂ν.prod ν ∂μ := by simp only [hF]
      _ = ∫ t, G t ∂μ.prod (ν.prod ν) := (integral_prod _ hGi).symm
      _ = ∫ z, ∫ x, G (x,z) ∂μ ∂ν.prod ν := integral_prod_symm _ hGi
      _ = _ := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [G,map_mul]
        ring
  calc eLpNorm F 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (‖F x‖^2) ∂μ := by
        rw [square_lintegral]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    _ = ENNReal.ofReal (∫ x, ‖F x‖^2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun x => by positivity)).symm
    _ = ‖∫ x, ((‖F x‖^2:ℝ):ℂ) ∂μ‖ₑ := by
        rw [integral_complex_ofReal,← ofReal_norm,Complex.norm_real,
          Real.norm_of_nonneg (integral_nonneg fun x => by positivity)]
    _ ≤ ∫⁻ z : Y × Y, ‖(conj (h z.1) * h z.2) * ∫ x, conj (b x z.1) * b x z.2 ∂μ‖ₑ
        ∂ν.prod ν := by
        rw [hT]
        exact enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z : Y × Y, M z * ‖h z.1‖ₑ * ‖h z.2‖ₑ ∂ν.prod ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hk] with z hz
        rw [enorm_mul,enorm_mul,RCLike.enorm_conj]
        calc _ ≤ (‖h z.1‖ₑ * ‖h z.2‖ₑ) * M z := by gcongr
          _ = _ := by ring
    _ ≤ B * eLpNorm h 2 ν * eLpNorm h 2 ν := lintegral_schur hM hr hs hh.1 hh.1
    _ = _ := by ring

end Curvature.Optical.Lapse.FixedExterior
