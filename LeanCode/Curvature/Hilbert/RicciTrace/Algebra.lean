import Curvature.Algebra.ThreeDimensional
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The norm of a three-dimensional curvature array

For `st:fd006-1:ricci-trace`, reduce both skew pairs to their three
cyclic representatives. The square sum over this block gives the
exact norm identity, requiring only skewness in the two pairs.
-/

noncomputable section

namespace Curvature.Hilbert.RicciTrace

theorem model {R : FourArray Spatial} (h : PairSkew R) : R = spatialModel (spatialRicci R) := by
  apply sub_eq_zero.mp
  apply spatial_eq_zero (h.sub (spatialModel_skew _))
  intro i j
  change (∑ k, (R k i k j - spatialModel (spatialRicci R) k i k j)) = 0
  rw [Finset.sum_sub_distrib]
  change spatialRicci R i j - spatialRicci (spatialModel (spatialRicci R)) i j = 0
  rw [spatialRicci_model,sub_self]

theorem pair_sum (f : Spatial → Spatial → ℝ)
    (hd : ∀ i, f i i = 0) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * ∑ i, f (barL i) (barR i) := by
  simp only [Fin.sum_univ_three,hd]
  change (0 + f 0 1 + f 0 2) + (f 1 0 + 0 + f 1 2) + (f 2 0 + f 2 1 + 0) =
    2 * (f 1 2 + f 2 0 + f 0 1)
  rw [hs 1 0,hs 0 2,hs 2 1]
  ring

theorem skew_square (R : FourArray Spatial) (h : PairSkew R) :
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) =
      4 * ∑ i, ∑ j, R (barL i) (barR i) (barL j) (barR j) ^ 2 := by
  have he (a b) := pair_sum (fun k l => R a b k l ^ 2)
    (fun k => by rw [h.second_diag]; norm_num)
    (fun k l => by rw [h.second a b k l,neg_sq])
  have ht := pair_sum (fun i j => ∑ k, ∑ l, R i j k l ^ 2)
    (fun i => by simp [h.first_diag]) (fun i j => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by rw [h.first i j k l,neg_sq])
  rw [ht]
  simp only [he,← Finset.mul_sum]
  ring

theorem model_pair (P : Block) (i j : Spatial) :
    spatialModel P (barL i) (barR i) (barL j) (barR j) =
      (if i = j then P.trace/2 else 0) - P j i := by
  have ht : P.trace = P 0 0 + P 1 1 + P 2 2 := Fin.sum_univ_three _
  unfold spatialModel
  fin_cases i <;> fin_cases j <;> simp +decide [delta,barL,barR,ht] <;> ring

theorem model_row (P : Block) (i : Spatial) :
    (∑ j, spatialModel P (barL i) (barR i) (barL j) (barR j) ^ 2) =
      (∑ j, P j i ^ 2) + ((P.trace/2)^2 - P.trace * P i i) := by
  have he (j) : spatialModel P (barL i) (barR i) (barL j) (barR j) ^ 2 =
      P j i ^ 2 + if i = j then (P.trace/2)^2 - P.trace * P i i else 0 := by
    rw [model_pair]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,if_pos rfl]
      ring
    · rw [if_neg h,if_neg h]
      ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem square {R : FourArray Spatial} (h : PairSkew R) (P : Block)
    (hp : ∀ i j, P i j = ∑ k, R k i k j) :
    (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) =
      4 * (∑ i, ∑ j, P i j ^ 2) - P.trace ^ 2 := by
  have hm : R = spatialModel P := (model h).trans (congrArg spatialModel
    (Matrix.ext fun i j => (hp i j).symm))
  rw [skew_square R h,hm]
  simp_rw [model_row]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,show (∑ i, P i i) = P.trace from rfl,
    Finset.sum_comm]
  norm_num
  ring

end Curvature.Hilbert.RicciTrace
