import Curvature.Green.LogLapse.Bochner
import Curvature.ReferenceLapse.Low.Length

/-!
# Pointwise inequalities for the gradient of the lapse

For `st:fd154-2:lapse-gradient`. In the Bochner identity for a solution of `Δn = |k|²n` with
`0 ≤ n ≤ 1` the term `|k|²|dn|²` has a favourable sign, so the Laplacian of `|dn|²/2` is bounded
below by `|∇²n|² - |Ric||dn|² - 2|dn||k||∇k|`. For the regularized length the Hessian term
absorbs `|du|²` and division by `√(|dn|² + τ²)` gives the scalar inequality.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse
open Harmonic (X laplacian)
open Green.LogLapse (K V dK R z f P f_eq smooth_V potential_pair ricci_bound)
open DivCurl.Recovery.Kato (regularize)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {n : M → ℝ} {k : Tensor.Field X M 0 2} {t : ℝ}

theorem bochner_lower (hk : Tensor.RegularOn b₀ ∞ k univ) (hn : ContMDiff I ℝ₀ ∞ n)
    (h₀ : ∀ x, n x ∈ Icc (0:ℝ) 1) (he : ∀ x, laplacian hg n x = V hg k x * n x) (x : M) :
    P hg n x ^ 2 ≤ (1/2:ℝ) * laplacian hg (fun y => hg.differentialNorm n y ^ 2) x +
      R hg x * hg.differentialNorm n x ^ 2 +
      2 * hg.differentialNorm n x * K hg k x * dK hg k x := by
  have H := hg.bochner_energy hn b₀ x
  change (1/2:ℝ) * laplacian hg (f hg n) x =
    P hg n x ^ 2 + mvfderiv I (laplacian hg n) x (gradient I g n x) + _ at H
  have hl : laplacian hg n = V hg k * n := funext he
  rw [hl,mvfderiv_mul ((smooth_V hg hk).mdifferentiable (by simp) x)
    (hn.mdifferentiable (by simp) x),add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    ← hg.gradient_pairing n] at H
  have h₁ : 0 ≤ V hg k x * g x (gradient I g n x) (gradient I g n x) := by
    have := f_eq hg n x
    unfold f at this
    rw [this]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₂ := potential_pair hg hk n x
  have h₃ : |n x * mvfderiv I (V hg k) x (gradient I g n x)| ≤
      2 * z hg n x * K hg k x * dK hg k x := by
    rw [abs_mul,abs_of_nonneg (h₀ x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h₀ x).2).trans h₂
  have h₄ := neg_le_of_abs_le (ricci_bound hg n x)
  rw [f_eq hg] at h₄
  rw [show f hg n = fun y => hg.differentialNorm n y ^ 2 from funext (f_eq hg n)] at H
  have h₅ := neg_le_of_abs_le h₃
  unfold z at h₄ h₅
  linarith only [H,h₁,h₄,h₅]

/-- The one-sided inequality for `u = √(|dn|² + τ²) - τ`. -/
theorem regularized_upper (hk : Tensor.RegularOn b₀ ∞ k univ) (hn : ContMDiff I ℝ₀ ∞ n)
    (h₀ : ∀ x, n x ∈ Icc (0:ℝ) 1) (he : ∀ x, laplacian hg n x = V hg k x * n x) (ht : 0 < t)
    (x : M) : -laplacian hg (regularize (hg.differentialNorm n) t) x ≤
      R hg x * hg.differentialNorm n x + 2 * K hg k x * dK hg k x := by
  have H := Length.gradient hg hn
  have hz := hg.differentialNorm_nonneg n x
  have hw := Length.root_pos (hg.differentialNorm n) ht x
  have hu : hg.differentialNorm n x ≤ √(hg.differentialNorm n x ^ 2 + t ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hr : 0 ≤ R hg x := Real.sqrt_nonneg _
  have hK : 0 ≤ K hg k x := Real.sqrt_nonneg _
  have hD : 0 ≤ dK hg k x := Real.sqrt_nonneg _
  have h₂ := pow_le_pow_left₀ (hg.differentialNorm_nonneg _ x) (H.regularize_deriv ht x) 2
  change _ ≤ P hg n x ^ 2 at h₂
  apply le_of_mul_le_mul_left _ hw
  linarith only [H.laplacian_regularize ht x,bochner_lower hg hk hn h₀ he x,h₂,
    mul_le_mul_of_nonneg_left hu (show 0 ≤ R hg x * hg.differentialNorm n x +
      2 * K hg k x * dK hg k x by positivity)]

end Curvature.ReferenceLapse
