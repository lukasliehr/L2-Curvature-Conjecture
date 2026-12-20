import Curvature.Harmonic.Finish.Coefficient.Gradient
import Curvature.Harmonic.Finish.Density

/-!
# Density coefficient in ordered derivatives

For `st:fd019-3:coefficient` the pointwise chain rule is applied before
taking the Hilbert sum. Its second-order term has one bilinear factor
acting on two copies of the gradient.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Extension.Ball.Density
open RicciCoordinates (Mat)

namespace Coefficient

open Sobolev (axis gradient_norm_sq)
variable {C : ℝ} {x : X}

section Chain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → E} {S : E → F}

private theorem chain_second (hg : ContDiffAt ℝ ∞ g x) (hS : ContDiffAt ℝ ∞ S (g x))
    (i j : Fin 3) :
    D₂ (S ∘ g) x i j =
      fderiv ℝ S (g x) (D₂ g x i j) +
      fderiv ℝ (fderiv ℝ S) (g x) (D₁ g x i) (D₁ g x j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ S) (g x) :=
    (hS.fderiv_right (m := (∞:ℕ∞ω)) (by simp)).differentiableAt (by simp)
  have ha : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℝ S y :=
    ((hS.of_le (ENat.one_le_iff_ne_zero_withTop.mpr (by simp))).eventually
      (by simp)).mono fun _ h => h.differentiableAt one_ne_zero
  have he : fderiv ℝ (S ∘ g) =ᶠ[𝓝 x] fun y =>
      (fderiv ℝ S (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [df_near hg,hg.continuousAt.eventually ha] with y hy hy'
    exact fderiv_comp y hy' hy
  have h₁ : DifferentiableAt ℝ (fun y => fderiv ℝ S (g y)) x := hd.comp x (df hg)
  change fderiv ℝ (fderiv ℝ (S ∘ g)) x (axis i) (axis j) = _
  rw [he.fderiv_eq, fderiv_clm_comp h₁ (df' hg), fderiv_fun_comp x hd (df hg)]
  rfl

private theorem linear_bound (T : E →L[ℝ] F) (ht : ‖T‖ ≤ C) (v : Sobolev.Gradient 3 E) :
    ‖row (fun i => T (v i))‖ ≤ C * ‖v‖ := by
  have hc := (norm_nonneg T).trans ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [row_sq, mul_pow, gradient_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_of_opNorm_le ht (v i)) _

private theorem linear_second_bound (T : E →L[ℝ] F) (ht : ‖T‖ ≤ C) (v : Hessian 3 E) :
    ‖block (fun i j => T (v i j))‖ ≤ C * ‖v‖ := by
  have hc := (norm_nonneg T).trans ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [gradient_norm_sq, mul_pow, gradient_norm_sq v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (linear_bound T ht (v i)) _

private theorem bilinear_bound (T : E →L[ℝ] E →L[ℝ] F) (ht : ‖T‖ ≤ C)
    (v : Sobolev.Gradient 3 E) :
    ‖block (fun i j => T (v i) (v j))‖ ≤ C * ‖v‖ ^ 2 := by
  have hc := (norm_nonneg T).trans ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [gradient_norm_sq, sq ‖v‖, ← mul_assoc, mul_pow, mul_pow,
    gradient_norm_sq v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← gradient_norm_sq v, mul_right_comm, ← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (linear_bound _ (T.le_of_opNorm_le ht (v i)) v) _

theorem chain_bound (hg : ContDiffAt ℝ ∞ g x) (hS : ContDiffAt ℝ ∞ S (g x))
    (h₁ : ‖fderiv ℝ S (g x)‖ ≤ C) (h₂ : ‖fderiv ℝ (fderiv ℝ S) (g x)‖ ≤ C) :
    ‖D₁ (S ∘ g) x‖ ≤ C * ‖D₁ g x‖ ∧
    ‖D₂ (S ∘ g) x‖ ≤ C * (‖D₂ g x‖ + ‖D₁ g x‖ ^ 2) := by
  constructor
  · rw [D₁, fderiv_comp x (hS.differentiableAt (by simp)) (df hg)]
    exact linear_bound _ h₁ (D₁ g x)
  · have he : D₂ (S ∘ g) x =
        block (fun i j => fderiv ℝ S (g x) (D₂ g x i j)) +
        block (fun i j => fderiv ℝ (fderiv ℝ S) (g x) (D₁ g x i) (D₁ g x j)) :=
      PiLp.ext fun i => PiLp.ext fun j => chain_second hg hS i j
    rw [he, mul_add]
    exact (norm_add_le _ _).trans
      (add_le_add (linear_second_bound _ h₁ _) (bilinear_bound _ h₂ _))

end Chain

/-- Uniform two-jet estimate for composition with the divergence density. -/
theorem density_jets : ∃ C : ℝ, 1 ≤ C ∧ ∀ {g : X → Mat 3} {x : X},
    ContDiffAt ℝ ∞ g x → (g x).IsSymm → ‖g x - 1‖ ≤ 1/4 →
      let f := densityMatrix ∘ g - 1
      ‖f x‖ ≤ C * ‖g x - 1‖ ∧
      ‖D₁ f x‖ ≤ C * ‖D₁ g x‖ ∧
      ‖D₂ f x‖ ≤ C * (‖D₂ g x‖ + ‖D₁ g x‖^2) := by
  obtain ⟨C,hC,h⟩ := density_bound
  refine ⟨C,hC,?_⟩
  intro g x hg hs hb
  obtain ⟨h₀,h₁,h₂⟩ := h (g x) hs hb
  dsimp only
  rw [D₁_sub_one,D₂_sub_one]
  exact ⟨h₀,chain_bound hg (density_smooth (positive_of_close hs hb)) h₁ h₂⟩

end Coefficient
end Curvature.Harmonic.Finish
