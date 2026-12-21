import Curvature.Green.LogLapse.Bochner.Calculus
import Curvature.Green.LogLapse.Bochner.Square
import Curvature.DivCurl.CompactParts

/-!
# A single positive regularization of the gradient

For `st:global-maximal:lapse-W2`, work with the smooth function
`u = √(1 + f)` throughout. Differentiating `f = u² - 1` avoids a
derivative of the length at a zero of the gradient.
-/

open Filter Module Set Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Green.LogLapse

open Harmonic (X laplacian)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {w : M → ℝ}

theorem gradient_pair_le (a b : M → ℝ) (x : M) :
    |mvfderiv I a x (gradient I g b x)| ≤ hg.differentialNorm a x * hg.differentialNorm b x := by
  have he : Real.sqrt (f hg b x) = hg.differentialNorm b x := by
    rw [f_eq hg,Real.sqrt_sq (show 0 ≤ z hg b x from hg.differentialNorm_nonneg b x)]
    rfl
  exact (DivCurl.differential_bound hg a x (gradient I g b x)).trans_eq (congrArg (_ * ·) he)

theorem u_square (w : M → ℝ) (x : M) : u hg w x ^ 2 = 1 + f hg w x :=
  Real.sq_sqrt (by rw [f_eq hg]; positivity)

theorem u_bounds (w : M → ℝ) (x : M) :
    1 ≤ u hg w x ∧ z hg w x ≤ u hg w x ∧ u hg w x ≤ 1 + z hg w x := by
  have hz : 0 ≤ z hg w x := hg.differentialNorm_nonneg _ _
  have hu : 0 ≤ u hg w x := Real.sqrt_nonneg _
  have he := u_square hg w x
  rw [f_eq hg] at he
  exact ⟨le_of_sq_le_sq (by nlinarith) hu,le_of_sq_le_sq (by linarith) hu,
    le_of_sq_le_sq (by linarith) (by positivity)⟩

theorem smooth_f (hw : ContMDiff I ℝ₀ ∞ w) : ContMDiff I ℝ₀ ∞ (f hg w) :=
  Bochner.smooth_energy hg.toSmoothMetric hw

theorem smooth_u (hw : ContMDiff I ℝ₀ ∞ w) : ContMDiff I ℝ₀ ∞ (u hg w) := by
  intro x
  have h := (contMDiffAt_const (c := (1:ℝ))).add (smooth_f hg hw x)
  exact ContDiffAt.comp_contMDiffAt (f := fun q => 1 + f hg w q)
    (Real.contDiffAt_sqrt (by rw [f_eq hg]; positivity)) h

theorem regularized_deriv (hw : ContMDiff I ℝ₀ ∞ w) (x : M) (v : TangentSpace I x) :
    mvfderiv I (f hg w) x v = 2 * u hg w x * mvfderiv I (u hg w) x v := by
  have he : f hg w = (fun t : ℝ => t^2-1) ∘ u hg w :=
    funext fun y => by rw [Function.comp_apply,u_square]; ring
  have h₂ : HasDerivAt (fun t : ℝ => t^2-1) (2 * u hg w x) (u hg w x) := by
    simpa using! ((hasDerivAt_id' (u hg w x)).pow 2).sub_const 1
  rw [he]
  exact real_deriv (smooth_u hg hw) x h₂ v

theorem du_bound (hw : ContMDiff I ℝ₀ ∞ w) (x : M) :
    hg.differentialNorm (u hg w) x ≤ P hg w x := by
  obtain ⟨e⟩ := DivCurl.frame_nonempty hg (by simp [X]) x
  have hp : 0 < u hg w x := zero_lt_one.trans_le (u_bounds hg w x).1
  have he : z hg (f hg w) x = 2 * u hg w x * z hg (u hg w) x := by
    have hu : 0 ≤ z hg (u hg w) x := hg.differentialNorm_nonneg _ _
    have hf : 0 ≤ z hg (f hg w) x := hg.differentialNorm_nonneg _ _
    apply (sq_eq_sq₀ hf (by positivity : 0 ≤ 2 * u hg w x * z hg (u hg w) x)).mp
    rw [mul_pow,← f_eq hg,← f_eq hg,frame_energy hg e,frame_energy hg e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [regularized_deriv hg hw,mul_pow]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * u hg w x by positivity)
  exact he.symm.le.trans ((df_bound hg hw x).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (u_bounds hg w x).2.1 (by norm_num)) (Real.sqrt_nonneg _)))

theorem laplacian_u (hw : ContMDiff I ℝ₀ ∞ w) (x : M) :
    u hg w x * laplacian hg (u hg w) x =
      (1/2:ℝ) * laplacian hg (f hg w) x - hg.differentialNorm (u hg w) x ^ 2 := by
  have hu := smooth_u hg hw
  have hc : ContMDiff I ℝ₀ ∞ (fun y => 2 * u hg w y) := contMDiff_const.mul hu
  have h := laplacian_chain hg (smooth_f hg hw) hc hu (regularized_deriv hg hw) x
  have h₂ : HasDerivAt (fun t : ℝ => 2*t) 2 (u hg w x) := by
    simpa using! (hasDerivAt_id' (u hg w x)).const_mul 2
  have he : mvfderiv I (fun y => 2 * u hg w y) x (gradient I g (u hg w) x) =
      2 * mvfderiv I (u hg w) x (gradient I g (u hg w) x) :=
    real_deriv hu x h₂ _
  rw [he,← hg.gradient_pairing] at h
  have hsq := f_eq hg (u hg w) x
  unfold f z at hsq
  linarith only [h,hsq]

end Curvature.Green.LogLapse
