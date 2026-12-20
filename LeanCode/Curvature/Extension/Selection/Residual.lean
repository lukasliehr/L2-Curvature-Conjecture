import Curvature.Extension.Selection.Sizes
import Curvature.Calculus.Products

/-!
# Residual estimates on the closed correction ball

The quantitative part of `st:classical-extension:selection`. The bound on
the correction derivative uses its vanishing at the origin, the specified
second derivative bound and the sum norm on correction and seed.
-/

open Metric Set Curvature.Calculus Curvature.Hilbert.ImplicitBall
open scoped ContDiff
noncomputable section

namespace Curvature.Extension.Selection

variable {E Y Z P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {τ K : ℝ} {M : ℕ → ℝ}

/-- The positive-order estimates, with no order-zero bound assumed. -/
structure MapBounds (f : E → Y) (τ : ℝ) (M : ℕ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (ball 0 τ)
  zero : f 0 = 0
  deriv : ∀ i : ℕ, 1 ≤ i → ∀ t ∈ ball 0 τ, ‖iteratedFDeriv ℝ i f t‖ ≤ M i

namespace MapBounds

variable {f : E → Y} {x : E} (h : MapBounds f τ M)

theorem linear_size (h : MapBounds f τ M) (hx : x ∈ ball 0 τ) : ‖f x‖ ≤ M 1 * ‖x‖ := by
  have hp := (norm_nonneg x).trans_lt (show ‖x‖ < τ by simpa [mem_ball] using hx)
  have he := (convex_ball (0 : E) τ).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (C := M 1)
    (fun t ht => (h.smooth.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by simp))
    (fun t ht => by simpa only [norm_iteratedFDeriv_one] using h.deriv 1 le_rfl t ht)
    (mem_ball_self hp) hx
  simpa only [h.zero, sub_zero] using he

theorem bounded (h : MapBounds f τ M) : BoundedJets f (ball 0 τ) := by
  refine ⟨fun j => if j = 0 then |M 1| * τ else M j, fun j t ht => ?_⟩
  dsimp only
  split
  next hz =>
    subst j
    rw [norm_iteratedFDeriv_zero]
    exact (h.linear_size ht).trans (mul_le_mul (le_abs_self _)
      (by simpa [mem_ball] using (mem_ball.mp ht).le) (norm_nonneg _) (abs_nonneg _))
  next hz => exact h.deriv j (by omega) t ht

theorem first_difference (h : MapBounds f τ M) (hx : x ∈ ball 0 τ) :
    ‖fderiv ℝ f x - fderiv ℝ f 0‖ ≤ M 2 * ‖x‖ := by
  have hp := (norm_nonneg x).trans_lt (show ‖x‖ < τ by simpa [mem_ball] using hx)
  have hf : ContDiffOn ℝ ∞ (fderiv ℝ f) (ball 0 τ) :=
    h.smooth.fderiv_of_isOpen isOpen_ball (by simp)
  have hb (t) (ht : t ∈ ball (0 : E) τ) : ‖fderiv ℝ (fderiv ℝ f) t‖ ≤ M 2 := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h.deriv 2 (by decide) t ht
  simpa only [sub_zero] using (convex_ball (0 : E) τ).norm_image_sub_le_of_norm_fderiv_le
    (fun t ht => (hf.contDiffAt (isOpen_ball.mem_nhds ht)).differentiableAt (by simp))
    hb (mem_ball_self hp) hx

end MapBounds

variable {F : Domain Z P → Y} {p : P} {z z' : Z}

theorem residual_zero (hs : Sizes τ K M) (hf : MapBounds F τ M)
    (hp : ‖p‖ < 2 * threshold τ K M) : ‖F (pair 0 p)‖ ≤ M 1 * ‖p‖ := by
  simpa only [pair_norm, norm_zero, zero_add] using
    hf.linear_size (hs.in_domain hp (mem_closedBall_self hs.radius_pos.le))

theorem residual_dx (hs : Sizes τ K M) (hf : MapBounds F τ M) (hd : Dx F 0 0 = 0)
    (hp : ‖p‖ < 2 * threshold τ K M) (hz : z ∈ closedBall 0 (radius τ K M)) :
    ‖Dx F z p‖ ≤ 1 / (4 * K) := by
  have he : Dx F z p = (fderiv ℝ F (pair z p) - fderiv ℝ F 0).comp (horizontal Z P) := by
    rw [ContinuousLinearMap.sub_comp]
    change Dx F z p = Dx F z p - Dx F 0 0
    rw [hd, sub_zero]
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) horizontal_le).trans ?_)
  exact (hf.first_difference (hs.in_domain hp hz)).trans
    ((mul_le_mul_of_nonneg_left (hs.in_range hp hz) (hs.M_pos 2 (by decide)).le).trans
      hs.contraction_size)

theorem residual_lipschitz (hs : Sizes τ K M) (hf : MapBounds F τ M) (hd : Dx F 0 0 = 0)
    (hp : ‖p‖ < 2 * threshold τ K M) (hz : z ∈ closedBall 0 (radius τ K M))
    (hz' : z' ∈ closedBall 0 (radius τ K M)) :
    ‖F (pair z p) - F (pair z' p)‖ ≤ 1 / (4 * K) * ‖z - z'‖ := by
  refine (convex_closedBall (0 : Z) (radius τ K M)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun t => F (pair t p)) (f' := fun t => Dx F t p) (fun t ht => ?_)
    (fun _ ht => residual_dx hs hf hd hp ht) hz' hz
  have hf' := hf.smooth.contDiffAt (isOpen_ball.mem_nhds (hs.in_domain hp ht))
  exact ((hf'.differentiableAt (by simp)).hasFDerivAt.comp t
    (horizontal_derivative t p)).hasFDerivWithinAt

end Curvature.Extension.Selection
