import Curvature.Green.LogLapse.Bochner.Regularize

/-!
# Pointwise Bochner estimates for the logarithmic lapse

For `st:global-maximal:lapse-W2`, keep the full Hessian term in the
Bochner formula. Completing the square gives the lower estimate for
the outer cutoff. The same Hessian term bounds the differential of
the positive regularization for the inner test.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Green.LogLapse

open Harmonic (X laplacian)
open Tensor

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {w n : M → ℝ} {k : Field X M 0 2}

theorem smooth_V (hk : RegularOn Initial.basis ∞ k univ) :
    ContMDiff I ℝ₀ ∞ (V hg k) :=
  hg.smooth_tensor_square hk.coarea

theorem bochner_eq (hk : RegularOn Initial.basis ∞ k univ) (hw : ContMDiff I ℝ₀ ∞ w)
    (he : ∀ x, laplacian hg w x = V hg k x - f hg w x) (x : M) :
    (1/2:ℝ) * laplacian hg (f hg w) x =
      P hg w x ^ 2 - mvfderiv I (f hg w) x (gradient I g w x) +
        mvfderiv I (V hg k) x (gradient I g w x) +
        hg.ricciValue x (gradient I g w x) (gradient I g w x) := by
  have H := hg.bochner_energy hw Initial.basis x
  change (1/2:ℝ) * laplacian hg (f hg w) x =
    P hg w x ^ 2 + mvfderiv I (laplacian hg w) x (gradient I g w x) + _ at H
  have hl : laplacian hg w = V hg k - f hg w := funext he
  rw [hl,mvfderiv_sub ((smooth_V hg hk).mdifferentiable (by simp) x)
    ((smooth_f hg hw).mdifferentiable (by simp) x),sub_apply] at H
  linarith only [H]

theorem potential_pair (hk : RegularOn Initial.basis ∞ k univ) (w : M → ℝ) (x : M) :
    |mvfderiv I (V hg k) x (gradient I g w x)| ≤ 2 * z hg w x * K hg k x * dK hg k x := by
  refine (gradient_pair_le hg (V hg k) w x).trans
    ((mul_le_mul_of_nonneg_right (dV_bound hg hk x) (hg.differentialNorm_nonneg w x)).trans_eq ?_)
  unfold z
  ring

theorem bochner_lower (hk : RegularOn Initial.basis ∞ k univ) (hw : ContMDiff I ℝ₀ ∞ w)
    (he : ∀ x, laplacian hg w x = V hg k x - f hg w x) (x : M) :
    (P hg w x ^ 2 + f hg w x ^ 2) / 36 ≤
      (1/2:ℝ) * laplacian hg (f hg w) x + R hg x * f hg w x +
      2 * z hg w x * K hg k x * dK hg k x + 4 * V hg k x ^ 2 := by
  linarith only [hessian_lower hg hw x (he x),bochner_eq hg hk hw he x,
    neg_le_of_abs_le (potential_pair hg hk w x),neg_le_of_abs_le (ricci_bound hg w x)]

theorem bochner_upper (hk : RegularOn Initial.basis ∞ k univ) (hw : ContMDiff I ℝ₀ ∞ w)
    (he : ∀ x, laplacian hg w x = V hg k x - f hg w x) (x : M) :
    -laplacian hg (u hg w) x ≤
      2 * z hg w x * P hg w x + 2 * K hg k x * dK hg k x + R hg x * z hg w x := by
  have hz : 0 ≤ z hg w x := hg.differentialNorm_nonneg w x
  have hu := (u_bounds hg w x).2.1
  have hu' := zero_lt_one.trans_le (u_bounds hg w x).1
  have hp : 0 ≤ P hg w x := Real.sqrt_nonneg _
  have hr : 0 ≤ R hg x := Real.sqrt_nonneg _
  have hK : 0 ≤ K hg k x := Real.sqrt_nonneg _
  have hD : 0 ≤ dK hg k x := Real.sqrt_nonneg _
  have h₁ : mvfderiv I (f hg w) x (gradient I g w x) ≤ 2 * z hg w x * P hg w x * z hg w x :=
    (le_abs_self _).trans ((gradient_pair_le hg _ _ _).trans
      (mul_le_mul_of_nonneg_right (df_bound hg hw x) hz))
  have h₂ := pow_le_pow_left₀ (hg.differentialNorm_nonneg (u hg w) x) (du_bound hg hw x) 2
  have h₃ := neg_le_of_abs_le (ricci_bound hg w x)
  rw [f_eq hg] at h₃
  apply le_of_mul_le_mul_left _ hu'
  linarith only [laplacian_u hg hw x,bochner_eq hg hk hw he x,h₁,h₂,h₃,
    neg_le_of_abs_le (potential_pair hg hk w x),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 * z hg w x * P hg w x +
      2 * K hg k x * dK hg k x + R hg x * z hg w x by positivity)]

/-- The two inequalities and the differential bounds use the same
positive lapse and the same ordered covariant derivative of k. -/
theorem pointwise (hk : RegularOn Initial.basis ∞ k univ) (hn : ContMDiff I ℝ₀ ∞ n)
    (hp : ∀ x, 0 < n x) (he : ∀ x, laplacian hg n x = V hg k x * n x) :
    Pointwise hg k (Real.log ∘ n) := by
  have hw := smooth_log hn hp
  have hl := laplacian_log hg hn hp he
  exact ⟨hw,smooth_f hg hw,smooth_V hg hk,smooth_u hg hw,f_eq hg _,
    df_bound hg hw,dV_bound hg hk,du_bound hg hw,
    bochner_lower hg hk hw hl,bochner_upper hg hk hw hl⟩

end Curvature.Green.LogLapse
