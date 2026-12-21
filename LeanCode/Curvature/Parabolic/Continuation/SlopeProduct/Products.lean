import Curvature.Analysis.FiniteHolder

/-!
# Multiplying interpolated factors at the exact exponents

For `st:strip:slope-product`, retain one slot per factor. The
nonnegative exponent rules make the argument valid when either
of the endpoint norms vanishes.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Parabolic.Continuation.SlopeProduct

variable {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X] {μ : Measure X}
    {n : ι → ℕ} {m : ℕ} {e B A : ℝ}

omit [Nonempty ι] in
theorem reciprocals (hn : ∀ i, 0 < n i) (hs : ∑ i, n i = m) (hm : 0 < m) :
    (∑ i, (ENNReal.ofReal (2*(m:ℝ)/n i))⁻¹) = (2:ℝ≥0∞)⁻¹ := by
  have he (i) : (ENNReal.ofReal (2*(m:ℝ)/n i))⁻¹ =
      ENNReal.ofReal ((n i : ℝ)/(2*m)) := by
    have := hn i
    rw [← ENNReal.ofReal_inv_of_pos (by positivity),inv_div]
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),← Finset.sum_div,
    ← Nat.cast_sum,hs]
  have h : (0:ℝ) < m := by exact_mod_cast hm
  rw [show (m:ℝ)/(2*m) = (2:ℝ)⁻¹ by field_simp,ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

theorem powers (hs : ∑ i, n i = m) (hm : 0 < m) (he : 0 ≤ e) (hB : 0 ≤ B) :
    (∏ i, A * e ^ (1-(n i:ℝ)/m) * B ^ ((n i:ℝ)/m)) =
      A ^ Fintype.card ι * e ^ (Fintype.card ι-1) * B := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht (i) (_ : i ∈ Finset.univ) : 0 ≤ 1 - (n i:ℝ)/m := by
    refine sub_nonneg.mpr ((div_le_iff₀ hm').mpr ?_)
    rw [one_mul]
    exact Nat.cast_le.mpr ((Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hs)
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos
  have ha : (∑ i, (n i:ℝ)/m) = 1 := by
    rw [← Finset.sum_div,← Nat.cast_sum,hs,div_self hm'.ne']
  have hb : (∑ i, (1 - (n i:ℝ)/m)) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib,ha,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one,Nat.cast_sub hc,Nat.cast_one]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    ← Real.rpow_sum_of_nonneg he ht,
    ← Real.rpow_sum_of_nonneg hB (fun _ _ => by positivity),ha,hb,
    Real.rpow_natCast,Real.rpow_one]

theorem products {f : ι → X → ℝ} (hn : ∀ i, 0 < n i) (hs : ∑ i, n i = m) (hm : 0 < m)
    (he : 0 ≤ e) (hB : 0 ≤ B)
    (hf : ∀ i, MemLp (f i) (ENNReal.ofReal (2*(m:ℝ)/n i)) μ ∧
      lpNorm (f i) (ENNReal.ofReal (2*(m:ℝ)/n i)) μ ≤ A * e ^ (1-(n i:ℝ)/m) * B ^ ((n i:ℝ)/m)) :
    MemLp (fun x => ∏ i, f i x) 2 μ ∧
      (eLpNorm (fun x => ∏ i, f i x) 2 μ).toReal ≤ A^Fintype.card ι * e^(Fintype.card ι-1) * B := by
  have hh := holder_finset_prod (f := f) Finset.univ_nonempty (reciprocals hn hs hm)
    (fun i _ => (hf i).1)
  rw [toReal_eLpNorm hh.1.1]
  exact ⟨hh.1,hh.2.trans ((Finset.prod_le_prod (fun _ _ => lpNorm_nonneg)
    (fun i _ => (hf i).2)).trans_eq (powers hs hm he hB))⟩

end Curvature.Parabolic.Continuation.SlopeProduct
