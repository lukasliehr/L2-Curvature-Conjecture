import Curvature.Optical.Buffer.Increment
import Curvature.Optical.ParameterInverse
import Curvature.Optical.Section.Background.Integration

/-!
# Change of labels and integration in the buffer

Remark `st:a19-optical-buffer:background`. The local inverse with parameters is
`Optical.parameter_inverse` and the iterated integrals are `Section.Background.tonelli`
and `tonelli_symm`. This file has the L² product on real functions and the increment
formula with a right derivative.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Buffer

section Product

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- The integral of a product of nonnegative square integrable functions. -/
theorem product_integral (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h₁ : 0 ≤ᵐ[μ] f)
    (h₂ : 0 ≤ᵐ[μ] g) : Integrable (fun x => f x * g x) μ ∧
      ∫ x, f x * g x ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := Section.Background.holder_mul (𝕜 := ℝ) (p := 2) (q := 2) (r := 1) hf.1 hg.1
    (ENNReal.HolderTriple.inv_add_inv_eq_inv 2 2 1)
  have ht : eLpNorm f 2 μ * eLpNorm g 2 μ ≠ ⊤ := ENNReal.mul_ne_top hf.2.ne hg.2.ne
  have hi : Integrable (fun x => f x * g x) μ :=
    memLp_one_iff_integrable.mp ⟨hf.1.mul hg.1,h.trans_lt ht.lt_top⟩
  refine ⟨hi,?_⟩
  have h₀ : 0 ≤ᵐ[μ] fun x => f x * g x := by
    filter_upwards [h₁,h₂] with x hx hy using mul_nonneg hx hy
  rw [← ENNReal.toReal_mul,integral_eq_lintegral_of_nonneg_ae h₀ hi.1]
  refine ENNReal.toReal_mono ht (le_trans (le_of_eq ?_) h)
  rw [eLpNorm_one_eq_lintegral_enorm]
  exact lintegral_congr_ae (h₀.mono fun x hx => (Real.enorm_of_nonneg hx).symm)

/-- The case `g = 1` on a compact interval. -/
theorem interval_integral {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc a b))) (h : ∀ t ∈ Icc a b, 0 ≤ f t) :
    ∫ t in a..b, f t ≤ √(b - a) * (eLpNorm f 2 (volume.restrict (Icc a b))).toReal := by
  have hg : MemLp (fun _ : ℝ => (1:ℝ)) 2 (volume.restrict (Icc a b)) := memLp_const 1
  have h₁ := (product_integral hf hg ((ae_restrict_mem measurableSet_Icc).mono h)
    (.of_forall fun _ => zero_le_one)).2
  have hn : (eLpNorm (fun _ : ℝ => (1:ℝ)) 2 (volume.restrict (Icc a b))).toReal = √(b - a) := by
    rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top,Measure.restrict_apply_univ,Real.volume_Icc]
    simp [Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hab) _),
      ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab)]
  rw [hn,mul_comm] at h₁
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  simpa only [mul_one] using h₁

end Product

/-- The increment of a function with a right derivative in the interior. -/
theorem right_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E} (hu : ContinuousOn u (Icc a b))
    (h : ∀ t ∈ Ioo a b, HasDerivWithinAt u (v t) (Ioi t) t) (hv : IntervalIntegrable v volume a b) :
    u b - u a = ∫ t in a..b, v t ∧ ‖∫ t in a..b, v t‖ ≤ ∫ t in a..b, ‖v t‖ :=
  ⟨(intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hu h hv).symm,
    intervalIntegral.norm_integral_le_integral_norm hab⟩

end Curvature.Optical.Buffer
