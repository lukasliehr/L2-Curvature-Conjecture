import Curvature.Angular.Comparison.Pointwise
import Curvature.Angular.Rotations.Moments

/-!
# Error between the actual mask and the polynomial form

The kernel dominating the difference is nonnegative, so Schur's estimate
can be applied to the error. The signed polynomial form itself is retained.
-/

open Filter MeasureTheory Finset

noncomputable section

namespace Curvature.Angular

theorem errorKernel_continuous (N : ℕ) (ρ c C : ℝ) :
    Continuous (errorKernel N ρ c C) := by
  unfold errorKernel errorPolynomial
  exact (((continuous_x.pow _).div_const _).add
    (continuous_const.mul (continuous_x.pow _))).add
      (continuous_const.mul ((continuous_T N).comp continuous_x))

private theorem integral_T (N : ℕ) (w : Sphere) :
    (∫ z, T N (x z w) ∂σ) = ((N - 1 : ℕ) : ℝ) * (4 * Real.pi) := by
  have hc : Continuous (fun z => x z w) :=
    continuous_x.comp (continuous_id.prodMk continuous_const)
  have hi (j : ℕ) : Integrable (fun z => ((j : ℝ) + 1) * x z w ^ j) σ :=
    (continuous_const.mul (hc.pow j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold T
  rw [integral_finsetSum _ (fun j _ => hi j)]
  calc
    _ = ∑ _j ∈ range (N - 1), 4 * Real.pi := by
      refine sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_x_pow]
      field_simp
    _ = _ := by simp

variable {N : ℕ} {ρ c C : ℝ}

/-- Integrating the three summands, with no division by the degree of the
empty polynomial when `N = 1`. -/
theorem errorKernel_mass (hN : 1 ≤ N) (ρ c C : ℝ) (w : Sphere) :
    (∫ z, errorKernel N ρ c C (z, w) ∂σ) =
      4 * Real.pi * (1 / (threshold ρ c * ((N : ℝ) + 1)) + 1 +
        threshold ρ C * ((N : ℝ) - 1)) := by
  have hc : Continuous (fun z => x z w) :=
    continuous_x.comp (continuous_id.prodMk continuous_const)
  have hi (k : ℕ) : Integrable (fun z => x z w ^ k) σ :=
    (hc.pow k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ht : Integrable (fun z => T N (x z w)) σ :=
    ((continuous_T N).comp hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : Integrable (fun z => x z w ^ N / threshold ρ c + N * x z w ^ (N - 1)) σ :=
    ((hi N).div_const _).add ((hi (N - 1)).const_mul _)
  simp only [errorKernel, errorPolynomial]
  rw [integral_add hsum (ht.const_mul _),
    integral_add ((hi N).div_const _) ((hi (N - 1)).const_mul _), integral_div, integral_const_mul,
    integral_const_mul, integral_T, integral_x_pow, integral_x_pow,
    Nat.cast_sub hN, Nat.cast_one, sub_add_cancel]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [mul_div_cancel₀ _ hN']
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem errorKernel_nonneg (hr : 0 < ρ) (hc : 0 < c) (hC : 0 < C) (N : ℕ)
    (p : Sphere × Sphere) : 0 ≤ errorKernel N ρ c C p :=
  errorPolynomial_nonneg N (threshold_pos hr hc) (threshold_pos hr hC).le (x_mem _ _).1

theorem errorKernel_lintegral (hr : 0 < ρ) (hc : 0 < c) (hC : 0 < C) (w : Sphere) :
    (∫⁻ z, ENNReal.ofReal (errorKernel (approxOrder ρ c C) ρ c C (z, w)) ∂σ) ≤
      ENNReal.ofReal (4 * Real.pi * (1 + 2 * C / c)) := by
  let N := approxOrder ρ c C
  have hi : Integrable (fun z => errorKernel N ρ c C (z, w)) σ :=
    ((errorKernel_continuous N ρ c C).comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun z => errorKernel_nonneg hr hc hC N (z, w)),
    errorKernel_mass (approxOrder_pos hr hc hC)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨hb, ha⟩ := approxOrder_bounds hr hc hC
  rw [mul_div_assoc]
  linarith only [hb, ha]

/-- Lemma 80.65 (`st:p1-sphere:comparison`). The estimate uses the original
mask, for any of its representatives. -/
theorem Admissible.comparison {m : Sphere × Sphere → ℝ} (hm : Admissible ρ c C m)
    {X : Sphere → Space} (hX : MemLp X 2 σ) (ht : Tangent X) :
    |form (kernel ℝ m) X X - approxForm (approxOrder ρ c C) X| ≤
      4 * Real.pi * (1 + 2 * C / c) * lpNorm X 2 σ ^ 2 := by
  let N := approxOrder ρ c C
  let H := errorKernel N ρ c C
  have hc := hm.c_pos
  have hC := hc.trans_le hm.le
  have hs (z w : Sphere) : H (z, w) = H (w, z) := by
    unfold H errorKernel
    simp only [x_comm z w]
  have hcol := errorKernel_lintegral hm.rho_pos hc hC
  have hrow (z : Sphere) : (∫⁻ w, ENNReal.ofReal (H (z, w)) ∂σ) ≤
      ENNReal.ofReal (4 * Real.pi * (1 + 2 * C / c)) := by
    simp_rw [hs z]
    exact hcol z
  obtain ⟨hi, hbound⟩ := integral_schur (H := H) (M := 4 * Real.pi * (1 + 2 * C / c))
    (errorKernel_continuous N ρ c C).measurable (errorKernel_nonneg hm.rho_pos hc hC N)
    (by positivity) (.of_forall hrow) (.of_forall hcol) hX hX
  rw [form, approxForm, ← integral_sub (hm.integrable_kernel_inner hX hX)
    (approx_integrable N hX), ← Real.norm_eq_abs, sq, ← mul_assoc]
  apply le_trans _ hbound
  apply norm_integral_le_of_norm_le hi
  simpa only [Real.norm_eq_abs] using hm.error_ae N ht

end Curvature.Angular
