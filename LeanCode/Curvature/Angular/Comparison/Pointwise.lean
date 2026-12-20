import Curvature.Angular.Comparison.RealForm
import Curvature.Angular.Comparison.Scalar
import Curvature.Angular.Identity.Kernel

/-!
# Comparing the real kernel with its polynomial approximation

Lemma 80.65 (`st:p1-sphere:comparison`). The estimate is valid on the diagonal
as well. The two factors of the chord length come from distinct projections.
-/

open Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

def errorKernel (N : ℕ) (ρ c C : ℝ) (p : Sphere × Sphere) : ℝ :=
  errorPolynomial N (threshold ρ c) (threshold ρ C) (x p.1 p.2)

private theorem projected_error {m u d l r U V ρ c C : ℝ} (N : ℕ)
    (hr : 0 < ρ) (hc : 0 < c) (hC : 0 < C) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (he : d ^ 2 / 4 = 1 - u)
    (hn : d < c * ρ → m = 0) (hf : C * ρ < d → m = 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hl : |l| ≤ d * U) (hlr : |r| ≤ d * V) :
    |(-4 * m / d ^ 4) * (l * r) - T N u / 4 * (-l * r)| ≤
      errorPolynomial N (threshold ρ c) (threshold ρ C) u * U * V := by
  have ha := threshold_pos hr hc
  have hb := threshold_pos hr hC
  have hH := errorPolynomial_nonneg N ha hb.le hu
  rcases hd.eq_or_lt with rfl | hd'
  · have hl₀ : l = 0 := abs_nonpos_iff.mp (by simpa using hl)
    simpa [hl₀] using mul_nonneg (mul_nonneg hH hU) hV
  let y := d ^ 2 / 4
  have hy : 0 < y := by unfold y; positivity
  have hn' (h : y < threshold ρ c) : m = 0 := by
    apply hn
    apply (sq_lt_sq₀ hd (mul_pos hc hr).le).mp
    rw [mul_pow]
    unfold threshold y at h
    linarith only [h]
  have hf' (h : threshold ρ C < y) : m = 1 := by
    apply hf
    apply (sq_lt_sq₀ (mul_pos hC hr).le hd).mp
    rw [mul_pow]
    unfold threshold y at h
    linarith only [h]
  have herr := mask_error N ha hb.le hm hu hy he hn' hf'
  have heq : -4 * m / d ^ 4 * (l * r) - T N u / 4 * (-l * r) =
      -(m / y - y * T N u) * (l * r) / d ^ 2 := by
    unfold y
    field_simp
    ring
  rw [heq, abs_div, abs_mul, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg d)]
  apply (div_le_iff₀ (by positivity : 0 < d ^ 2)).mpr
  exact (mul_le_mul herr (mul_le_mul hl hlr (abs_nonneg _) (mul_nonneg hd hU))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hH).trans_eq (by ring)

variable {ρ c C : ℝ} {m : Sphere × Sphere → ℝ} {X : Sphere → Space}

theorem Admissible.error_ae (hm : Admissible ρ c C m) (N : ℕ) (ht : Tangent X) :
    ∀ᵐ p ∂pairMeasure,
      |⟪kernel ℝ m p (X p.2), X p.1⟫ - approxIntegrand N X p| ≤
        errorKernel N ρ c C p * ‖X p.1‖ * ‖X p.2‖ := by
  have ht' : ∀ᵐ (z : Sphere) ∂σ, ⟪(z : Space), X z⟫ = 0 := ht
  have h₁ := (Measure.quasiMeasurePreserving_fst (ν := σ)).ae ht'
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := σ)).ae ht'
  filter_upwards [hm.bounds, hm.near, hm.far, h₁, h₂] with p hb hn hf hx hy
  have hl : ⟪(p.2 : Space), X p.1⟫ = -⟪diff p, X p.1⟫ := by
    rw [diff, inner_sub_left, hx, zero_sub, neg_neg]
  have hr : ⟪(p.1 : Space), X p.2⟫ = ⟪diff p, X p.2⟫ := by
    rw [diff, inner_sub_left, hy, sub_zero]
  rw [kernel_inner_real, approxIntegrand, hl, hr]
  exact projected_error N hm.rho_pos hm.c_pos (hm.c_pos.trans_le hm.le) hb
    (x_mem p.1 p.2).1 (norm_nonneg (diff p)) (one_sub_x p.1 p.2).symm hn hf
    (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)

end Curvature.Angular
