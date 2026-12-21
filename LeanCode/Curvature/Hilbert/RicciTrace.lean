import Curvature.Hilbert.RicciTrace.Summation

/-!
# Ricci controls all curvature jets in dimension three

Lemma `st:fd006-1:ricci-trace`. The identity on the complementary
pairs gives a coefficient of two. Retain the stated factor of nine
for the subsequent intrinsic estimates.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.IsRiemannian
open Harmonic (X)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

theorem ricci_trace_two (a : ℕ) (p : M) :
    hg.tensorNorm (hg.jetTensor a p) ≤ 2 * hg.tensorNorm (hg.ricciJetTensor a p) := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num]
  exact Hilbert.RicciTrace.tensor_bound hg a p

theorem ricci_trace (a : ℕ) (p : M) :
    hg.tensorNorm (hg.jetTensor a p) ≤ 9 * hg.tensorNorm (hg.ricciJetTensor a p) :=
  (hg.ricci_trace_two a p).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

end Curvature.IsRiemannian
