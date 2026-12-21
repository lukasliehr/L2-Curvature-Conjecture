import Curvature.Harmonic.Exterior.Low.Arrays

/-!
# Dropping the nonnegative weight powers

The full ordered metric Hessian counts a mixed pair twice at most.
For the second form the ordered and multi-index norms at order one
agree. The proof uses restricted volume throughout.

See `st:fd019-4:weighted-low`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart

open Weighted (MemWeighted MemSobolev LocalSobolev Region vol weightedNorm exterior ordered
  orderedAt ordered_weak ordered_weight_comparison weight weight_ge_one)
open LimitNotation (classicalArray)
open Extension.Ball.Density (D₁ D₂)
open RicciCoordinates (Mat)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {u : X → E}

private theorem lower_ordered (hs : ContDiffOn ℝ ∞ u Ω) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (classicalArray j u) 2 (vol Ω) ≤
      eLpNorm (fun x => weight x ^ t • ordered Ω j u x) 2 (vol Ω) := by
  rw [← eLpNorm_congr_ae (ordered_classical hs j)]
  apply eLpNorm_mono
  intro x
  have hh := Real.one_le_rpow (weight_ge_one x) ht
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hh)]
  exact le_mul_of_one_le_left (norm_nonneg _) hh

private theorem weighted_ordered_sq (hs : LocalSobolev Ω 2 u) :
    orderedAt weight Ω 2 (-1/2) u ^ 2 ≤ 2 * weightedNorm Ω 2 (-1/2) u ^ 2 := by
  refine (pow_le_pow_left₀ zero_le (ordered_weight_comparison hs (-1/2)).2 2).trans_eq ?_
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  norm_num [Nat.factorial]

theorem low_gradient_sq (hs : ContDiffOn ℝ ∞ u Ω) :
    hnorm Ω 1 (D₁ u) ^ 2 ≤ 2 * weightedNorm Ω 2 (-1/2) u ^ 2 := by
  have hh := Weighted.classical_localSobolev (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  refine le_trans ?_ (weighted_ordered_sq hh)
  have he₁ : eLpNorm (classicalArray 1 u) 2 (vol Ω) = eLpNorm (D₁ u) 2 (vol Ω) :=
    eLpNorm_congr_norm_ae (.of_forall (Finish.classical_first u))
  have he₂ : eLpNorm (classicalArray 2 u) 2 (vol Ω) = eLpNorm (D₂ u) 2 (vol Ω) :=
    eLpNorm_congr_norm_ae ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx =>
      Finish.classical_second u (hs.contDiffAt (Ω.isOpen.mem_nhds hx)))
  rw [hnorm_first_sq hs,← he₁,← he₂,orderedAt,one_div,
    ← ENNReal.rpow_two (x := _ ^ (_:ℝ)),ENNReal.rpow_inv_rpow two_ne_zero,Fin.sum_univ_three]
  exact add_le_add (le_add_left (pow_le_pow_left₀ zero_le (lower_ordered hs 1 (by norm_num)) _))
    (pow_le_pow_left₀ zero_le (lower_ordered hs 2 (by norm_num)) _)

theorem low_second_sq (hs : ContDiffOn ℝ ∞ u Ω) :
    hnorm Ω 1 u ^ 2 ≤ weightedNorm Ω 1 (-3/2) u ^ 2 := by
  have hh := Weighted.classical_localSobolev (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1))
  have he := (ordered_weight_comparison hh (-3/2)).2
  rw [show (1:ℕ).factorial = 1 from rfl,Nat.cast_one,Real.sqrt_one,ENNReal.ofReal_one,one_mul] at he
  refine le_trans ?_ (pow_le_pow_left₀ zero_le he 2)
  rw [hnorm_classical_sq hs,orderedAt,one_div,
    ← ENNReal.rpow_two (x := _ ^ (_:ℝ)),ENNReal.rpow_inv_rpow two_ne_zero]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ zero_le
    (lower_ordered hs i.val (by have := Nat.cast_nonneg (α := ℝ) i.val; linarith)) _

theorem low_gradient (hs : ContDiffOn ℝ ∞ u Ω) :
    hnorm Ω 1 (D₁ u) ≤ ENNReal.ofReal (Real.sqrt 2) * weightedNorm Ω 2 (-1/2) u := by
  apply Weighted.le_of_sq_eNorm
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num),
    ENNReal.ofReal_ofNat]
  exact low_gradient_sq hs

end Curvature.Harmonic.ExteriorChart
