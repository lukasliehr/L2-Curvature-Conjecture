import Curvature.Angular.Comparison.Polynomial
import Curvature.Angular.Forms
import Curvature.Angular.Product

/-!
# The polynomial quadratic form on real fields

The two inner products in `approxIntegrand` have their base points crossed.
The integrand is absolutely integrable for every pair of L² components, even
before imposing tangency.
-/

open Filter MeasureTheory Finset
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

theorem continuous_x : Continuous (fun p : Sphere × Sphere => x p.1 p.2) := by
  unfold x xSpace
  fun_prop

theorem continuous_T (N : ℕ) : Continuous (T N) := by
  unfold T
  fun_prop

theorem T_le_one (N : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    T N u ≤ T N 1 := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 _) (by positivity)

/-- The integrand of `B_N` from Lemma 80.64 (`st:p1-sphere:positive`). -/
def approxIntegrand (N : ℕ) (X : Sphere → Space) (p : Sphere × Sphere) : ℝ :=
  T N (x p.1 p.2) / 4 * (⟪(p.2 : Space), X p.1⟫ * ⟪(p.1 : Space), X p.2⟫)

def approxForm (N : ℕ) (X : Sphere → Space) : ℝ :=
  ∫ p, approxIntegrand N X p ∂pairMeasure

theorem approx_integrable (N : ℕ) {X : Sphere → Space} (hX : MemLp X 2 σ) :
    Integrable (approxIntegrand N X) pairMeasure := by
  have hc : Continuous (fun p : Sphere × Sphere => T N (x p.1 p.2) / 4) :=
    ((continuous_T N).comp continuous_x).div_const _
  have hs : AEStronglyMeasurable (approxIntegrand N X) pairMeasure := by
    have h₁ : Continuous (fun p : Sphere × Sphere => (p.1 : Space)) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun p : Sphere × Sphere => (p.2 : Space)) :=
      continuous_subtype_val.comp continuous_snd
    exact hc.aestronglyMeasurable.mul
      ((h₂.aestronglyMeasurable.inner hX.1.comp_fst).mul
        (h₁.aestronglyMeasurable.inner hX.1.comp_snd))
  refine ((product_integral hX hX).1.const_mul (T N 1 / 4)).mono' hs ?_
  refine ae_of_all _ fun p => ?_
  have h := x_mem p.1 p.2
  have ht := T_nonneg N h.1
  rw [Real.norm_eq_abs, approxIntegrand, abs_mul, abs_of_nonneg (div_nonneg ht (by norm_num)),
    abs_mul]
  have hproj (z : Sphere) (v : Space) : |⟪(z : Space), v⟫| ≤ ‖v‖ := by
    simpa using abs_real_inner_le_norm (z : Space) v
  exact mul_le_mul (div_le_div_of_nonneg_right (T_le_one N h) (by norm_num))
    (mul_le_mul (hproj _ _) (hproj _ _) (abs_nonneg _) (norm_nonneg _))
    (by positivity) (div_nonneg (T_nonneg _ zero_le_one) (by norm_num))

end Curvature.Angular
