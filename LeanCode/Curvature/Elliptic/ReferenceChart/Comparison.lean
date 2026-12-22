import Curvature.Elliptic.ReferenceChart.Jets

/-!
# Comparing Cartesian sums, square sums and ordered lists

For `st:fd038-2:products` apply the finite Cauchy–Schwarz
inequality to the multi-indices and to the spatial orders.
The ordered square sum counts each weak partial at least once
and at most m! times by the existing word multiplicity bound.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Elliptic.ReferenceChart

open Weighted (JetIndex StringIndex derivative unweightedNorm)
open Connection.Buffer (H)
open Extension.Classical (Word toIndex sum_word_bounds)

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def multiCost (m : ℕ) := √(Fintype.card (JetIndex m) : ℝ)
def orderCost (m : ℕ) := √((m:ℝ)+1) * √(m.factorial : ℝ)

theorem multiCost_nonneg (m : ℕ) : 0 ≤ multiCost m := Real.sqrt_nonneg _

theorem orderCost_nonneg (m : ℕ) : 0 ≤ orderCost m := by unfold orderCost; positivity

private theorem finite_sum {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ i, v i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, v i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1:ℝ)) v

theorem square_bounds (u : Space m E) :
    ‖squareMap m E u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ multiCost m * ‖squareMap m E u‖ := by
  rw [H.norm_eq]
  constructor
  · apply le_of_sq_le_sq _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg (multiCost_nonneg _) (norm_nonneg _))
  rw [mul_pow,multiCost,Real.sq_sqrt (by positivity),PiLp.norm_sq_eq_of_L2]
  exact finite_sum (fun i => ‖H.read i u‖)

theorem source_count (u : Space m E) :
    ‖squareMap m E u‖ ^ 2 ≤ ∑ j, ‖rowsMap m E u j‖ ^ 2 ∧
      ∑ j, ‖rowsMap m E u j‖ ^ 2 ≤ (m.factorial : ℝ) * ‖squareMap m E u‖ ^ 2 := by
  let a (α : JetIndex m) := ‖H.read α u‖ ^ 2
  have hn (α) : 0 ≤ a α := sq_nonneg _
  have hs : ‖squareMap m E u‖ ^ 2 = ∑ α, a α := PiLp.norm_sq_eq_of_L2 _ _
  have hr : ∑ j, ‖rowsMap m E u j‖ ^ 2 = ∑ σ : Word m, a (toIndex σ) := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => PiLp.norm_sq_eq_of_L2 _ _
  have hb := sum_word_bounds (fun α => ENNReal.ofReal (a α))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => hn α),
    ← ENNReal.ofReal_sum_of_nonneg (fun σ _ => hn (toIndex σ)),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)] at hb
  rw [hs,hr]
  exact ⟨(ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => hn _)).mp hb.1,
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => hn _))).mp hb.2⟩

theorem rows_bounds (u : Space m E) :
    ‖squareMap m E u‖ ≤ ‖rowsMap m E u‖ ∧
      ‖rowsMap m E u‖ ≤ orderCost m * ‖squareMap m E u‖ := by
  obtain ⟨hl,hh⟩ := source_count u
  rw [PiLp.norm_eq_of_L1]
  constructor
  · exact le_of_sq_le_sq (hl.trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (orderCost_nonneg _) (norm_nonneg _))
  rw [orderCost,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_assoc]
  have h := finite_sum (fun j => ‖rowsMap m E u j‖)
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem norm_comparison {f : Field E} (hf : Mem m f) :
    unweightedNorm ⊤ m f ≤ unweighted m f ∧
    unweighted m f ≤ ENNReal.ofReal (multiCost m) * unweightedNorm ⊤ m f ∧
    unweightedNorm ⊤ m f ≤ orderedSum m f ∧
    orderedSum m f ≤ ENNReal.ofReal (orderCost m) * unweightedNorm ⊤ m f := by
  obtain ⟨u,he⟩ := hf.exists_class
  rw [squareMap_norm he,class_norm he,rowsMap_norm he,← ofReal_norm,← ofReal_norm,
    ← ofReal_norm,← ENNReal.ofReal_mul (multiCost_nonneg _),
    ← ENNReal.ofReal_mul (orderCost_nonneg _)]
  exact ⟨ENNReal.ofReal_le_ofReal (square_bounds u).1,ENNReal.ofReal_le_ofReal (square_bounds u).2,
    ENNReal.ofReal_le_ofReal (rows_bounds u).1,ENNReal.ofReal_le_ofReal (rows_bounds u).2⟩

end Curvature.Elliptic.ReferenceChart
