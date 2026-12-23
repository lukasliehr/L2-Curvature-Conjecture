import Curvature.Aggregation.LevelEstimate.Bands
import Curvature.Fourier.ProductL2

/-!
# The sections of the tests

For Lemma `opt:level`. Let `ν` be a measure on `Z`. A test `s(v,z)` is Borel, has a bounded
derivative in the level `v` and vanishes off a bounded interval times a set of finite measure. Its
sections `s(v,·)` form a measurable bounded family in `L²(ν)`. By the fundamental theorem of
calculus, the Cauchy--Schwarz inequality and Tonelli's theorem the increments satisfy
`‖s(b)-s(a)‖² ≤ ℓ ∫_a^b ‖∂_v s(w)‖² dw` for `0 ≤ b-a ≤ ℓ`. The estimate in a Hilbert space gives
the estimate for such tests.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology InnerProductSpace Real ComplexConjugate
noncomputable section

namespace Curvature.Aggregation.LevelEstimate

open ScalarSmoothing (len len_pos)
open Fourier.ProductL2 (slice coe_slice stronglyMeasurable_slice)
open TransportCap (square_norm)

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

/-- A Borel test with a bounded derivative in the level, supported in a bounded interval of levels
times a set of finite measure. -/
structure Test (ν : Measure Z) (s s' : ℝ × Z → ℂ) : Prop where
  meas : Measurable s
  meas' : Measurable s'
  deriv : ∀ v z, HasDerivAt (fun v => s (v,z)) (s' (v,z)) v
  box : ∃ (R K : ℝ) (A : Set Z), MeasurableSet A ∧ ν A ≠ ⊤ ∧
    (∀ v z, ‖s (v,z)‖ ≤ K ∧ ‖s' (v,z)‖ ≤ K) ∧ ∀ v z, R < |v| ∨ z ∉ A → s (v,z) = 0 ∧ s' (v,z) = 0

namespace Test

variable {s s' : ℝ × Z → ℂ} (h : Test ν s s')
include h

/-- The sections are bounded in the mean square, uniformly in the level. -/
theorem section_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v,
    ∫⁻ z, ‖s (v,z)‖ₑ ^ 2 ∂ν ≤ C ∧ ∫⁻ z, ‖s' (v,z)‖ₑ ^ 2 ∂ν ≤ C := by
  obtain ⟨R,K,A,hA,hν,hK,h₀⟩ := h.box
  refine ⟨ENNReal.ofReal (K ^ 2) * ν A,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν,fun v => ?_⟩
  have h₁ (f : ℝ × Z → ℂ) (hf : ∀ z, ‖f (v,z)‖ ≤ K) (hf₀ : ∀ z, z ∉ A → f (v,z) = 0) :
      ∫⁻ z, ‖f (v,z)‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (K ^ 2) * ν A := by
    rw [← lintegral_indicator_const hA]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,square_ofReal]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hf z) 2)
    · rw [hf₀ z hz,enorm_zero,zero_pow two_ne_zero]
      exact zero_le
  exact ⟨h₁ s (fun z => (hK v z).1) fun z hz => (h₀ v z (.inr hz)).1,
    h₁ s' (fun z => (hK v z).2) fun z hz => (h₀ v z (.inr hz)).2⟩

theorem memLp (v : ℝ) : MemLp (fun z => s (v,z)) 2 ν := by
  obtain ⟨C,hC,h₁⟩ := h.section_le
  refine ⟨(h.meas.comp measurable_prodMk_left).aestronglyMeasurable,?_⟩
  have h₂ : eLpNorm (fun z => s (v,z)) 2 ν ^ 2 < ⊤ := by
    rw [square_norm]
    exact (h₁ v).1.trans_lt hC.lt_top
  exact (ENNReal.pow_lt_top_iff.mp h₂).resolve_right two_ne_zero

/-- The norm of a section. -/
theorem slice_sq (v : ℝ) : ‖slice ν s v‖ₑ ^ 2 = ∫⁻ z, ‖s (v,z)‖ₑ ^ 2 ∂ν := by
  rw [Lp.enorm_def,eLpNorm_congr_ae (coe_slice (h.memLp v)),square_norm]

theorem slice_bounded : ∃ K : ℝ, ∀ v, ‖slice ν s v‖ ≤ K := by
  obtain ⟨C,hC,h₁⟩ := h.section_le
  refine ⟨√C.toReal,fun v => Real.le_sqrt_of_sq_le ?_⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal hC,← square_ofReal,h.slice_sq]
  exact (h₁ v).1

theorem slice_support : ∃ R : ℝ, ∀ v, R < |v| → slice ν s v = 0 := by
  obtain ⟨R,K,A,hA,hν,hK,h₀⟩ := h.box
  refine ⟨R,fun v hv => ?_⟩
  have h₁ := h.slice_sq v
  simp only [(h₀ v _ (.inl hv)).1,enorm_zero,zero_pow two_ne_zero,lintegral_zero] at h₁
  exact enorm_eq_zero.mp (eq_zero_of_pow_eq_zero h₁)

/-- The derivative has finite energy. -/
theorem energy_ne_top : ∫⁻ v, ∫⁻ z, ‖s' (v,z)‖ₑ ^ 2 ∂ν ≠ ⊤ := by
  obtain ⟨C,hC,h₁⟩ := h.section_le
  obtain ⟨R,K,A,hA,hν,hK,h₀⟩ := h.box
  have h₂ : ∫⁻ v, ∫⁻ z, ‖s' (v,z)‖ₑ ^ 2 ∂ν ≤ C * volume (Icc (-R) R) := by
    rw [← lintegral_indicator_const measurableSet_Icc]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ Icc (-R) R
    · rw [indicator_of_mem hv]
      exact (h₁ v).2
    · have hv' : R < |v| := lt_of_not_ge fun h => hv (abs_le.mp h)
      simp only [(h₀ v _ (.inl hv')).2,enorm_zero,zero_pow two_ne_zero,lintegral_zero]
      exact zero_le
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ?_) h₂
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-- The increments at a fixed point. -/
theorem increment (z : Z) {a b : ℝ} (hab : a ≤ b) : ‖s (b,z) - s (a,z)‖ₑ ^ 2 ≤
    ENNReal.ofReal (b - a) * ∫⁻ w in Ioc a b, ‖s' (w,z)‖ₑ ^ 2 := by
  obtain ⟨R,K,A,hA,hν,hK,h₀⟩ := h.box
  have hm : Measurable fun w => s' (w,z) := h.meas'.comp measurable_prodMk_right
  have hi : IntervalIntegrable (fun w => s' (w,z)) volume a b :=
    (intervalIntegrable_const (c := K)).mono_fun hm.aestronglyMeasurable
      (.of_forall fun w => (hK w z).2.trans (le_abs_self _))
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => h.deriv w z) hi
  rw [← h₁,intervalIntegral.integral_of_le hab]
  have h₂ := lintegral_mul_le (μ := volume.restrict (Ioc a b)) (f := fun _ => (1:ℝ))
    aestronglyMeasurable_const hm.aestronglyMeasurable
  simp only [enorm_one,one_mul] at h₂
  refine (pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans h₂) 2).trans_eq ?_
  rw [mul_pow,square_norm,square_norm]
  simp only [enorm_one,one_pow,lintegral_one,Measure.restrict_apply_univ,Real.volume_Ioc]

variable [SFinite ν]

/-- The increments of the sections. -/
theorem slice_increment {a b l : ℝ} (hab : a ≤ b) (hl : b ≤ a + l) :
    ‖slice ν s b - slice ν s a‖ₑ ^ 2 ≤
      ENNReal.ofReal l * ∫⁻ w in Ioc a b, ∫⁻ z, ‖s' (w,z)‖ₑ ^ 2 ∂ν := by
  have h₁ : ‖slice ν s b - slice ν s a‖ₑ ^ 2 = ∫⁻ z, ‖s (b,z) - s (a,z)‖ₑ ^ 2 ∂ν := by
    rw [Lp.enorm_def,square_norm]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (slice ν s b) (slice ν s a),coe_slice (h.memLp b),
      coe_slice (h.memLp a)] with z h₂ h₃ h₄
    rw [h₂,Pi.sub_apply,h₃,h₄]
  have h₂ : AEMeasurable (Function.uncurry fun (z : Z) (w : ℝ) => ‖s' (w,z)‖ₑ ^ 2)
      (ν.prod (volume.restrict (Ioc a b))) :=
    ((h.meas'.comp measurable_swap).enorm.pow_const 2).aemeasurable
  rw [h₁]
  refine (lintegral_mono fun z => h.increment z hab).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap h₂]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end Test

variable [SFinite ν] [SeparableSpace (Lp ℝ 2 ν)]

/-- The level estimate for Borel tests with bounded derivatives. -/
theorem test_estimate {E : ℝ} (hE₀ : 0 ≤ E) {n : ℕ} {W : ℝ × Z → ℂ} (hW : Measurable W)
    (hE : ∀ v, eLpNorm (fun z => W (v,z)) 2 ν ≤ ENNReal.ofReal E)
    {s s' : ℕ → ℝ × Z → ℂ} (h : ∀ j ≤ n, Test ν (s j) (s' j)) {q : ℕ → ℝ → ℂ}
    (hq : ∀ j ≤ n, MemLp (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1))))) :
    ‖∑ j ∈ Finset.range (n + 1), ∫ v : ℝ, (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)),
        Complex.exp (Complex.I * l * v) * q j l) * ∫ z, W (v,z) * conj (s j (v,z)) ∂ν‖ₑ ≤
      ENNReal.ofReal (32 * √(3 * π) * E) * (∑ j ∈ Finset.range (n + 1),
        eLpNorm (q j) 2 (volume.restrict (Icc ((2:ℝ) ^ j) (2 ^ (j + 1)))) ^ 2) ^ (1 / 2 : ℝ) *
      (eLpNorm (fun p => ⨆ j ∈ Finset.range (n + 1), ‖s j p‖ₑ) 2
          ((volume : Measure ℝ).prod ν) ^ 2 +
        ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) *
          eLpNorm (s' j) 2 ((volume : Measure ℝ).prod ν) ^ 2) ^ (1 / 2 : ℝ) := by
  have hmem (v : ℝ) : MemLp (fun z => W (v,z)) 2 ν :=
    ⟨(hW.comp measurable_prodMk_left).aestronglyMeasurable,(hE v).trans_lt ENNReal.ofReal_lt_top⟩
  have hn (v : ℝ) : ‖slice ν W v‖ ≤ E := by
    rw [← ENNReal.ofReal_le_ofReal_iff hE₀,ofReal_norm,Lp.enorm_def,
      eLpNorm_congr_ae (coe_slice (hmem v))]
    exact hE v
  have hj {j : ℕ} (hj : j ∈ Finset.range (n + 1)) : j ≤ n :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsup : Measurable fun p : ℝ × Z => ⨆ j ∈ Finset.range (n + 1), ‖s j p‖ₑ :=
    Measurable.biSup (Finset.range (n + 1) : Set ℕ) (Finset.countable_toSet _)
      fun j hj' => (h j (hj hj')).meas.enorm
  have h₁ := hilbert_estimate (n := n) (s := fun j => slice ν (s j))
    (δ := fun j v => ∫⁻ z, ‖s' j (v,z)‖ₑ ^ 2 ∂ν)
    (M := fun v => ∫⁻ z, (⨆ j ∈ Finset.range (n + 1), ‖s j (v,z)‖ₑ) ^ 2 ∂ν) hE₀
    (stronglyMeasurable_slice ν hW.stronglyMeasurable) hn
    (fun j hj' => stronglyMeasurable_slice ν (h j hj').meas.stronglyMeasurable)
    (fun j hj' => (h j hj').slice_bounded) (fun j hj' => (h j hj').slice_support)
    (fun j hj' => ((h j hj').meas'.enorm.pow_const 2).lintegral_prod_right')
    (fun j hj' => (h j hj').energy_ne_top)
    (fun j hj' a b hab hl => (h j hj').slice_increment hab hl)
    ((hsup.pow_const 2).lintegral_prod_right')
    (fun j hj' v => by
      rw [(h j hj').slice_sq]
      refine lintegral_mono fun z => pow_le_pow_left' ?_ 2
      exact le_biSup (fun j => ‖s j (v,z)‖ₑ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'))) hq
  have h₂ (j : ℕ) (hj' : j ∈ Finset.range (n + 1)) (v : ℝ) :
      ⟪slice ν (s j) v,slice ν W v⟫_ℂ = ∫ z, W (v,z) * conj (s j (v,z)) ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coe_slice ((h j (hj hj')).memLp v),coe_slice (hmem v)] with z h₃ h₄
    rw [h₃,h₄,RCLike.inner_apply]
  have h₃ : eLpNorm (fun p => ⨆ j ∈ Finset.range (n + 1), ‖s j p‖ₑ) 2
      ((volume : Measure ℝ).prod ν) ^ 2 =
        ∫⁻ v, ∫⁻ z, (⨆ j ∈ Finset.range (n + 1), ‖s j (v,z)‖ₑ) ^ 2 ∂ν := by
    rw [square_norm]
    simp only [enorm_eq_self]
    exact lintegral_prod _ (hsup.pow_const 2).aemeasurable
  have h₄ (j : ℕ) (hj' : j ∈ Finset.range (n + 1)) :
      eLpNorm (s' j) 2 ((volume : Measure ℝ).prod ν) ^ 2 =
        ∫⁻ v, ∫⁻ z, ‖s' j (v,z)‖ₑ ^ 2 ∂ν := by
    rw [square_norm]
    exact lintegral_prod _ ((h j (hj hj')).meas'.enorm.pow_const 2).aemeasurable
  have h₅ : ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) *
      eLpNorm (s' j) 2 ((volume : Measure ℝ).prod ν) ^ 2 =
        ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) *
          ∫⁻ v, ∫⁻ z, ‖s' j (v,z)‖ₑ ^ 2 ∂ν :=
    Finset.sum_congr rfl fun j hj' => by rw [h₄ j hj']
  have h₆ : ∑ j ∈ Finset.range (n + 1), ∫ v : ℝ, (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)),
      Complex.exp (Complex.I * l * v) * q j l) * ∫ z, W (v,z) * conj (s j (v,z)) ∂ν =
        ∑ j ∈ Finset.range (n + 1), ∫ v : ℝ, (∫ l in Icc ((2:ℝ) ^ j) (2 ^ (j + 1)),
          Complex.exp (Complex.I * l * v) * q j l) * ⟪slice ν (s j) v,slice ν W v⟫_ℂ :=
    Finset.sum_congr rfl fun j hj' => integral_congr_ae
      (.of_forall fun v => congrArg (_ * ·) (h₂ j hj' v).symm)
  rw [h₃,h₅,h₆]
  exact h₁

end Curvature.Aggregation.LevelEstimate
