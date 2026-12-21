import Curvature.Hilbert.RoughEnergy.Basic
import Curvature.Sequence.InitialHierarchy.Pointwise
import Curvature.DivCurl.CompactParts

/-!
# The pairing current tested by a squared cutoff

Use the covariant pairing current from the adjacent-derivative
estimate. For `st:fd006-1:rough-energy`, contract the two leading
derivatives before Cauchy–Schwarz. This retains exactly the
Laplacian and does not assume global control of the full Hessian.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Hilbert
open Harmonic (X volumeMeasure laplacian)
open Tensor Tensor.WeightedContractions
open DivCurl (Frame frame_nonempty)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
local notation "b₀" => Initial.basis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {x : M}
    {d : ℕ} {T : Field X M 0 d}

namespace RoughEnergy
open Sequence.InitialHierarchy (current current_divergence current_bound)

local notation "dT" => covariantDerivative b₀ hg.toSmoothMetric T

theorem divergence (hT : RegularOn b₀ ∞ T univ) (p : M) :
    hg.tensorNorm (dT p) ^ 2 ≤ hg.divergence (current hg T) p +
      hg.tensorNorm (rough hg T p) * hg.tensorNorm (T p) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  let c (U : Field X M 0 d) := fun J => components e.val 0 d (U p) (Fin.elim0,J)
  have hc : |∑ J, c T J * c (rough hg T) J| ≤
      hg.tensorNorm (rough hg T p) * hg.tensorNorm (T p) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [sq_abs,mul_pow,hg.covariant_square_ortho e.val e.property,
      hg.covariant_square_ortho e.val e.property,mul_comm]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (c T) (c (rough hg T))
  have hl := (neg_le_abs _).trans hc
  simp only [c,rough_components hg e,Finset.mul_sum] at hl
  rw [Finset.sum_comm] at hl
  rw [current_divergence hg hT e,add_assoc]
  exact le_add_of_nonneg_right (neg_le_iff_add_nonneg'.mp hl)

private theorem young {u v b t a D R : ℝ} (hθ : t ∈ Icc (0:ℝ) 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : b^2 ≤ D + v*u) (hr : |R| ≤ a * (u*b)) :
    t*t*b^2 ≤ 2 * (t*t*D + 2 * (t*R)) + 2 * (v*u) + 4*a^2*(u*u) := by
  have ht : t*t ≤ 1 := mul_le_one₀ hθ.2 hθ.1 hθ.2
  have hp := mul_le_mul_of_nonneg_left hd (mul_nonneg hθ.1 hθ.1)
  have hq := mul_le_mul_of_nonneg_right ht (mul_nonneg hv hu)
  have he := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hr) hθ.1
  linarith only [hp,hq,he,sq_nonneg (t*b-2*a*u)]

theorem localized (hT : RegularOn b₀ ∞ T univ) {θ : M → ℝ} {a : ℝ}
    (hθ : ContMDiff I ℝ₀ ∞ θ) (ht : ∀ p, θ p ∈ Icc (0:ℝ) 1)
    (ha : ∀ p, hg.differentialNorm θ p ≤ a) (p : M) :
    θ p * θ p * hg.tensorNorm (dT p) ^ 2 ≤
      2 * (θ p * θ p * hg.divergence (current hg T) p +
        mvfderiv I (θ*θ) p (current hg T p)) +
      2 * (hg.tensorNorm (rough hg T p) * hg.tensorNorm (T p)) +
      4*a^2 * (hg.tensorNorm (T p) * hg.tensorNorm (T p)) := by
  have hm := (hθ p).mdifferentiableAt (by simp)
  have he : mvfderiv I (θ*θ) p (current hg T p) =
      2 * (θ p * mvfderiv I θ p (current hg T p)) := by
    rw [mvfderiv_mul hm hm]
    simp [two_mul]
  rw [he]
  refine young (ht p) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (divergence hg hT p) ?_
  exact (DivCurl.differential_bound hg θ p _).trans
    (mul_le_mul (ha p) (current_bound hg T p) (Real.sqrt_nonneg _)
      ((hg.differentialNorm_nonneg θ p).trans (ha p)))

end RoughEnergy
end Curvature.Hilbert
