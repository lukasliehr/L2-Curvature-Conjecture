import Mathlib.Analysis.Real.Sqrt

/-!
# Finite Euclidean contractions

Lemmas `st:xb-204:finite-schwarz` and `st:xb-208:array-cauchy`.
A finset permits either a subarray or the full finite array.
-/

open Finset
noncomputable section

namespace Curvature

theorem finite_schwarz {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    |∑ i ∈ s, a i * b i| ≤ Real.sqrt (∑ i ∈ s, a i^2) * Real.sqrt (∑ i ∈ s, b i^2) := by
  apply abs_le'.mpr
  exact ⟨Real.sum_mul_le_sqrt_mul_sqrt s a b,by
    simpa only [neg_mul,Finset.sum_neg_distrib,neg_sq] using
      Real.sum_mul_le_sqrt_mul_sqrt s (fun i => -a i) b⟩

theorem array_cauchy {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    |∑ i, a i * b i| ≤ Real.sqrt (∑ i, a i^2) * Real.sqrt (∑ i, b i^2) :=
  finite_schwarz univ a b

end Curvature
