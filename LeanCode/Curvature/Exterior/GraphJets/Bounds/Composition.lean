import Curvature.Calculus.Principal
import Curvature.Optical.JetDifference

/-!
# A composition bound linear in the highest derivative

For `st:fd094-1:graph-jets`, the partition with one block is the
only term in which the full derivative order of the inner function
is used. The lower-order bound suffices in every other block.
-/

open Finset
open scoped ContDiff
noncomputable section

namespace Curvature.Exterior.GraphJets.Bounds

open Calculus (chainTerm chainTerm_bound chain_split properPartitions partSize_lt)
open Optical.JetProducts (jet jet_le value term nonneg C partitions one_le)
open Graph.JetBound (finite)

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m k : ℕ} {u : E → F} {f : F → G} {x : E} {B R T : ℝ}

private theorem remainder (hk : k ≤ m) (hR : 1 ≤ R)
    (hl : jet (m-1) u x ≤ R) (hf : jet m f (u x) ≤ B) :
    ‖∑ π ∈ properPartitions k, chainTerm f u x π‖ ≤ C m * R^m * B := by
  have hB := nonneg.trans hf
  have hR' := zero_le_one.trans hR
  have hcard : ((properPartitions k).card : ℝ) ≤ C m :=
    (Nat.cast_le.mpr (card_le_univ _)).trans (partitions hk)
  calc
    _ ≤ ∑ _π ∈ properPartitions k, B * R^m := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun π hπ => (chainTerm_bound π).trans ?_)
      refine mul_le_mul ((term (π.length_le.trans hk)).trans hf) ?_
        (prod_nonneg fun _ _ => norm_nonneg _) hB
      calc
        _ ≤ ∏ _i : Fin π.length, R := by
          refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
          exact (term (by have := partSize_lt hπ i; omega : π.partSize i ≤ m-1)).trans hl
        _ = R ^ π.length := by simp
        _ ≤ R ^ m := pow_le_pow_right₀ hR (π.length_le.trans hk)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm B,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard (by positivity)) hB

def compositionCost (m : ℕ) (R B : ℝ) := B * R + C m * R^m * B

theorem compositionCost_pos (m : ℕ) (hR : 1 ≤ R) (hB : 0 < B) :
    0 < compositionCost m R B := by
  have := one_le m
  unfold compositionCost
  positivity

theorem top_composition (hm : 1 ≤ m) (hR : 1 ≤ R) (hT : 0 ≤ T)
    (hf : ContDiffAt ℝ ∞ f (u x)) (hu : ContDiffAt ℝ ∞ u x)
    (hb : jet m f (u x) ≤ B) (hl : jet (m-1) u x ≤ R)
    (hh : jet m u x ≤ R * (1+T)) :
    jet m (f ∘ u) x ≤ compositionCost m R B * (1+T) := by
  have hB := nonneg.trans hb
  have hp : 0 ≤ C m * R^m * B := by have := one_le m; positivity
  have hd : ‖fderiv ℝ f (u x)‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_one] using (term (u := f) hm).trans hb
  apply jet_le
  intro k hk
  rw [compositionCost,add_mul,mul_assoc B]
  have hl' : 1 ≤ R * (1+T) := one_le_mul_of_one_le_of_one_le hR (le_add_of_nonneg_right hT)
  rcases Nat.eq_zero_or_pos k with rfl | hk'
  · rw [norm_iteratedFDeriv_zero,Function.comp_apply]
    exact (value.trans hb).trans ((le_mul_of_one_le_right hB hl').trans
      (le_add_of_nonneg_right (mul_nonneg hp (by positivity))))
  rw [chain_split hk' (hf.of_le (finite k)) (hu.of_le (finite k))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_mul hd ((term hk).trans hh) (norm_nonneg _) hB)
  · exact (remainder hk hR hl hb).trans (le_mul_of_one_le_right hp (le_add_of_nonneg_right hT))

theorem jet_apply {L : E → F →L[ℝ] G} (hL : ContDiffAt ℝ ∞ L x)
    (hu : ContDiffAt ℝ ∞ u x) (m : ℕ) :
    jet m (fun w => L w (u w)) x ≤ 2^m * jet m L x * jet m u x := by
  have h := Optical.JetProducts.bilinear (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hL hu m
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ nonneg) nonneg)
  exact mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_id_le)

theorem jet_pair {v : E → G} (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) (m : ℕ) :
    jet m (fun y => (u y,v y)) x ≤ max (jet m u x) (jet m v x) := by
  refine jet_le fun k hk => ?_
  rw [iteratedFDeriv_prodMk hu hv (finite k),ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (term hk) (term hk)

end Curvature.Exterior.GraphJets.Bounds
