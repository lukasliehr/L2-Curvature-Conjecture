import Curvature.Atoms.FourierScale
import Curvature.Measure.Coarea.Polar
import Curvature.Measure.Coarea.Background.Extension

/-!
# Positive-exponent Fourier integration on the radial half-line

Lemma 30.16, `st:coarea:radial-plancherel` (i). Use the same
unnormalized positive transform as in the weighted radial problem.
The factor after squaring in dimension one is exactly 2π.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.RadialPlancherel
open Atoms.FourierScale (kernel ordinary positive)
open Coarea.Polar (radial)

abbrev Positive := Ioi (0 : ℝ)

def extend (f : Positive → ℂ) := Function.extend Subtype.val f (fun _ => 0)

theorem extension {f : Positive → ℂ} (hf : Measurable f) :
    Measurable (extend f) ∧ (∀ r : Positive, extend f r = f r) ∧
      ∀ r ∉ Positive, extend f r = 0 :=
  Coarea.constant_extension measurableSet_Ioi hf 0

def line (f : ℝ → ℂ) (s : ℝ) := ∫ r, kernel r s * f r ∂radial

theorem line_eq (f : ℝ → ℂ) (s : ℝ) :
    line f s = ∫ r in Ioi (0:ℝ), Complex.exp (Complex.I * ↑(r*s)) * f r := by
  simp only [line,radial,kernel,mul_comm Complex.I]

theorem line_zero_extension (f : ℝ → ℂ) : line f = ordinary (Positive.indicator f) := by
  funext s
  rw [line,ordinary,radial,← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun r => ?_)
  by_cases hr : 0 < r <;> simp [Positive,indicator,hr]

theorem square {Y : Type*} [MeasurableSpace Y] (f : Y → ℂ) (μ : Measure Y) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

theorem mem_two {Y : Type*} [MeasurableSpace Y] {f : Y → ℂ} {μ : Measure Y}
    (hf : Measurable f) : MemLp f 2 μ ↔ (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) < ⊤ := by
  rw [← square]
  constructor
  · intro h
    exact ENNReal.pow_lt_top h.2
  · intro h
    exact ⟨hf.aestronglyMeasurable,lt_top_iff_ne_top.mpr fun he => by rw [he] at h; simp at h⟩

theorem line_integrable {f : ℝ → ℂ} (hf : Integrable f radial) (s : ℝ) :
    Integrable (fun r => kernel r s * f r) radial := by
  have hc : Continuous (fun r => kernel r s) := by unfold kernel; fun_prop
  refine hf.norm.mono' (hc.aestronglyMeasurable.mul hf.1) (.of_forall fun r => ?_)
  rw [norm_mul,kernel,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem line_bound (f : ℝ → ℂ) (s : ℝ) : ‖line f s‖ ≤ ∫ r, ‖f r‖ ∂radial := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul,kernel,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem line_plancherel {f : ℝ → ℂ} (hi : Integrable f radial) (hm : MemLp f 2 radial) :
    Continuous (line f) ∧
    (∫⁻ s, ‖line f s‖ₑ ^ 2) = ENNReal.ofReal (2*π) * ∫⁻ r, ‖f r‖ₑ ^ 2 ∂radial := by
  have hi' : Integrable (Positive.indicator f) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hi
  have hm' : MemLp (Positive.indicator f) 2 :=
    (memLp_indicator_iff_restrict measurableSet_Ioi).mpr hm
  obtain ⟨_,hc,he⟩ := Atoms.FourierScale.integral_rep hi' hm'
  rw [line_zero_extension]
  refine ⟨hc,?_⟩
  rw [← square,← square,← eLpNorm_congr_ae he,← Lp.enorm_def,← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _),Atoms.FourierScale.norm_sq,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
    Lp.enorm_def,eLpNorm_congr_ae hm'.coeFn_toLp,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi]

theorem line_data {f : ℝ → ℂ} (hf : Measurable f)
    (hi : (∫⁻ r, ‖f r‖ₑ ∂radial) < ⊤) (hm : (∫⁻ r, ‖f r‖ₑ ^ 2 ∂radial) < ⊤) :
    (∀ s, Integrable (fun r => kernel r s * f r) radial) ∧
    Continuous (line f) ∧ (∀ s, ‖line f s‖ ≤ ∫ r, ‖f r‖ ∂radial) ∧
    (∫⁻ s, ‖line f s‖ₑ ^ 2) = ENNReal.ofReal (2*π) * ∫⁻ r, ‖f r‖ₑ ^ 2 ∂radial := by
  have h : Integrable f radial := ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr hi⟩
  obtain ⟨hc,he⟩ := line_plancherel h ((mem_two hf).mpr hm)
  exact ⟨line_integrable h,hc,line_bound f,he⟩

end Curvature.Initial.RadialPlancherel
