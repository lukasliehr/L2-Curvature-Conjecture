import Curvature.Analysis.Sequence
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Scalar limits, triangle inequalities and finite norm sums

Sizes take values in `ℝ≥0∞` as in `st:sequence:conventions`. The finite
sequence of summands can be empty, and the countable sequence estimate
includes infinite norms. Passing to the real integral in the limit lemma
uses a separate proof of finiteness.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Curvature
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `st:xb-019:nonnegative-limit`, Part 3, Lemma 17.35. -/
theorem nonnegative_limit {u : ℕ → X → ℝ} {f : X → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n, Measurable (u n)) (hi : ∀ n, Integrable (u n) μ)
    (hp : ∀ n x, 0 ≤ u n x) (hb : ∀ n, (∫ x, u n x ∂μ) ≤ C)
    (ht : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have hm : Measurable f := measurable_of_tendsto_metrizable hu (tendsto_pi_nhds.mpr ht)
  have hf : 0 ≤ᵐ[μ] f := .of_forall fun x ↦ ge_of_tendsto' (ht x) fun n ↦ hp n x
  let U := fun n x ↦ ENNReal.ofReal (u n x)
  have hU (n : ℕ) : Measurable (U n) := ENNReal.measurable_ofReal.comp (hu n)
  have hL (x : X) : liminf (fun n ↦ U n x) atTop = ENNReal.ofReal (f x) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht x)).liminf_eq
  have hB (n : ℕ) : (∫⁻ x, U n x ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hp n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hF : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
    simp_rw [← hL]
    exact (lintegral_liminf_le hU).trans
      (liminf_le_of_frequently_le (Eventually.of_forall hB).frequently)
  have hfi : HasFiniteIntegral f μ :=
    (hasFiniteIntegral_iff_ofReal hf).mpr (hF.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨⟨hm.aestronglyMeasurable, hfi⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC hF

namespace Sequence

/-- Identify the scalar norm with the extended integral for a real exponent. -/
theorem scalar_finite (μ : Measure X) {p : ℝ} (hp : 1 ≤ p) (f : X → ℝ) :
    eLpNorm f (ENNReal.ofReal p) μ =
      (∫⁻ x, (ENNReal.ofReal |f x|) ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
  simp only [Real.enorm_eq_ofReal_abs]

theorem scalar_infty (μ : Measure X) (f : X → ℝ) :
    eLpNorm f ∞ μ = essSup (fun x ↦ ENNReal.ofReal |f x|) μ := by
  rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
  simp only [Real.enorm_eq_ofReal_abs]

/-- `st:xb-189:extended-triangle` (finite sums), including the essential
supremum exponent. On each side the norm is allowed to be infinite. -/
theorem extended_triangle (μ : Measure X) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (s : Finset J) (f : J → X → ℝ) (hf : ∀ j ∈ s, Measurable (f j)) :
    eLpNorm (fun x ↦ ∑ j ∈ s, f j x) p μ ≤ ∑ j ∈ s, eLpNorm (f j) p μ := by
  rw [show (fun x ↦ ∑ j ∈ s, f j x) = ∑ j ∈ s, f j from
    funext fun _ ↦ (Finset.sum_apply _ _ _).symm]
  exact eLpNorm_sum_le (fun j hj ↦ (hf j hj).aestronglyMeasurable) hp

/-- `st:xb-189:extended-triangle` (countable sequences). The discrete
measurable space is installed locally. The type can be empty. -/
theorem countable_triangle {I : Type*} [Countable I] {p : ℝ} (hp : 1 ≤ p)
    (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑' i, ENNReal.ofReal (a i + b i) ^ p) ^ (1 / p) ≤
      (∑' i, ENNReal.ofReal (a i) ^ p) ^ (1 / p) +
      (∑' i, ENNReal.ofReal (b i) ^ p) ^ (1 / p) := by
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSingletonClass I := ⟨fun _ ↦ trivial⟩
  have h (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
      eLpNorm u (ENNReal.ofReal p) Measure.count =
        (∑' i, ENNReal.ofReal (u i) ^ p) ^ (1 / p) := by
    rw [scalar_finite _ hp, lintegral_count]
    simp_rw [abs_of_nonneg (hu _)]
  have he : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hsum := eLpNorm_add_le (μ := Measure.count)
    (measurable_of_countable a).aestronglyMeasurable
    (measurable_of_countable b).aestronglyMeasurable he
  rw [h (a + b) (fun i ↦ add_nonneg (ha i) (hb i)), h a ha, h b hb] at hsum
  exact hsum

/-- `st:fd206-1:norm-sum` (first assertion). Domination plus a finite sum
of finite input bounds gives finiteness of both the sum and the output.
The result holds for the essential-supremum exponent as well. -/
theorem finite_norm_sum {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset J) (c : J → ℝ)
    (f : X → ℝ) (g : J → X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hg : ∀ i ∈ s, Measurable (g i))
    (hfin : ∀ i ∈ s, eLpNorm (g i) p μ < ∞)
    (hdom : ∀ᵐ x ∂μ, f x ≤ ∑ i ∈ s, c i * g i x) :
    eLpNorm f p μ ≤ (∑ i ∈ s, ENNReal.ofReal (c i) * eLpNorm (g i) p μ) ∧
    (∑ i ∈ s, ENNReal.ofReal (c i) * eLpNorm (g i) p μ) < ∞ ∧ MemLp f p μ := by
  have hle : eLpNorm f p μ ≤ ∑ i ∈ s, ENNReal.ofReal (c i) * eLpNorm (g i) p μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ ∑ i ∈ s, (c i • g i) x) p μ := by
        apply eLpNorm_mono_ae_real
        filter_upwards [hdom] with x hx
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hf₀ x), Pi.smul_apply, smul_eq_mul] using hx
      _ ≤ _ := by
        apply (extended_triangle μ hp s (fun i ↦ c i • g i)
          (fun i hi ↦ (hg i hi).const_smul _)).trans
        exact (Finset.sum_congr rfl fun i hi ↦ by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hc i hi)]).le
  have ht : (∑ i ∈ s, ENNReal.ofReal (c i) * eLpNorm (g i) p μ) < ∞ :=
    ENNReal.sum_lt_top.mpr fun i hi ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin i hi)
  exact ⟨hle, ht, hf.aestronglyMeasurable, hle.trans_lt ht⟩

/-- `st:fd206-1:norm-sum` (second assertion). The identity is valid even
when the right hand side is infinite. -/
theorem extended_norm_square (μ : Measure X) (p : ℝ≥0∞) (g : X → ℝ) :
    eLpNorm (fun x ↦ g x ^ 2) p μ = eLpNorm g (2 * p) μ ^ 2 := by
  simpa [Real.rpow_two, ENNReal.rpow_two, mul_comm, Real.norm_eq_abs, sq_abs] using
    eLpNorm_norm_rpow (μ := μ) (p := p) g (by norm_num : (0 : ℝ) < 2)

/-- Real-exponent specialization for the finite-sum callers of
`st:fd206-1:norm-sum`, using the full family of `n` terms. -/
theorem finite_norm_sum_real {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (c : Fin n → ℝ)
    (f : X → ℝ) (g : Fin n → X → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x)
    (hc : ∀ i, 0 ≤ c i) (hg : ∀ i, Measurable (g i))
    (hfin : ∀ i, eLpNorm (g i) (ENNReal.ofReal p) μ < ∞)
    (hdom : ∀ᵐ x ∂μ, f x ≤ ∑ i, c i * g i x) :
    eLpNorm f (ENNReal.ofReal p) μ ≤
      (∑ i, ENNReal.ofReal (c i) * eLpNorm (g i) (ENNReal.ofReal p) μ) ∧
    (∑ i, ENNReal.ofReal (c i) * eLpNorm (g i) (ENNReal.ofReal p) μ) < ∞ ∧
    MemLp f (ENNReal.ofReal p) μ := by
  have he : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  exact finite_norm_sum he Finset.univ c f g hf hf₀ (fun i _ ↦ hc i)
    (fun i _ ↦ hg i) (fun i _ ↦ hfin i) hdom

theorem extended_norm_square_real (μ : Measure X) (p : ℝ) (g : X → ℝ) :
    eLpNorm (fun x ↦ g x ^ 2) (ENNReal.ofReal p) μ =
      eLpNorm g (ENNReal.ofReal (2 * p)) μ ^ 2 := by
  rw [extended_norm_square, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end Sequence
end Curvature
