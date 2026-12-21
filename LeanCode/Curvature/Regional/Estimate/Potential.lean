import Curvature.DivCurl.Algebra
import Curvature.Regional.Estimate.Multiplier
import Curvature.Regional.Estimate.Slices

/-!
# Splitting the physical contraction in the reference frame

For `st:global-maximal:regional-estimate`, project the tangential
connection boosts from the whole error array and sum the nine
contracted scalar derivatives. The minus sign comes from the signed
second fundamental form.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional

open Registration DivCurl
local notation "A" => 𝓡∂ 4

variable {terminal : Bool} (R : UnitSlab terminal) (W : Field R 4)

def contraction (p : R.M) := ∑ j : Spatial, ∑ i, block R W p j i * R.C.k j i p

def errorBlock (p : R.M) : Block :=
  Matrix.of fun j i => R.potential.error R.C j p 0 i.succ

def remainder (p : R.M) := DivCurl.pair (block R W p) (errorBlock R p)

def output (a i : Spatial) (p : R.M) :=
  ∑ k, Connection.D A (R.C.e k) (R.boost a i) p * coeff R W a i k p

def term (a i : Spatial) (p : R.M) :=
  ∑ j, ∑ m, block R W p j i * (WeylArray.epsilon j m a * R.C.d (R.boost a i) p m)

theorem term_eq (a i : Spatial) (p : R.M) (hW : Weyl R p (W p)) :
    term R W a i p = length R W p * output R W a i p := by
  rw [term,output,Fin.sum_univ_succ (n := 3),coeff_zero,mul_zero,zero_add,Finset.mul_sum,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_left_comm,restore _ _ _ hW,numerator,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = R.C.d (R.boost a i) p m * _
  ring

private theorem reorder (f : Spatial → Spatial → Spatial → Spatial → ℝ) :
    (∑ j, ∑ i, ∑ m, ∑ a, f j i m a) = ∑ a, ∑ i, ∑ j, ∑ m, f j i m a := by
  rw [Finset.sum_comm (f := fun a i => ∑ j, ∑ m, f j i m a),Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (f := fun a j => ∑ m, f j i m a)]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem decompose (p : R.M) :
    contraction R W p = -(remainder R W p + ∑ a, ∑ i, term R W a i p) := by
  have he (j i : Spatial) : R.C.k j i p =
      -(errorBlock R p j i + ∑ m, ∑ a, WeylArray.epsilon j m a * R.C.d (R.boost a i) p m) := by
    have hc : R.potential.curl R.C j p 0 i.succ =
        ∑ m, ∑ a, WeylArray.epsilon j m a * R.C.d (R.boost a i) p m :=
      R.potential.curl_entry R.C j 0 i.succ p
    rw [← hc,errorBlock,Matrix.of_apply,Cartan.Potential.error,Matrix.sub_apply,
      (R.C.spatial_boost j i p).1,sub_add_cancel,neg_neg]
  simp only [contraction,he,mul_neg,Finset.sum_neg_distrib,mul_add,Finset.sum_add_distrib,
    remainder,DivCurl.pair,term,Finset.mul_sum]
  exact congrArg (fun x => -((∑ j, ∑ i, block R W p j i * errorBlock R p j i) + x))
    (reorder fun j i m a => block R W p j i *
      (WeylArray.epsilon j m a * R.C.d (R.boost a i) p m))

theorem errorBlock_bound (p : R.M) :
    blockNorm (errorBlock R p) ≤ errorLength R p := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun k : Slot =>
    ∑ l : Slot, R.potential.error R.C j p k l ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
  rw [Fin.sum_univ_succ (n := 3)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem remainder_bound (p : R.M) (hW : Weyl R p (W p)) :
    |remainder R W p| ≤ pressureConstant * length R W p ^ 2 * errorLength R p :=
  (pair_abs_le _ _).trans (mul_le_mul (symmetric_bound R W p hW).2 (errorBlock_bound R p)
    (blockNorm_nonneg _) (mul_nonneg pressureConstant_nonneg (sq_nonneg _)))

variable {R W} {D : Set R.M}

theorem continuous_contraction (hw : ContinuousFieldOn R W D) :
    ContinuousOn (contraction R W) D :=
  continuousOn_finsetSum (Finset.univ : Finset Spatial) fun j _ =>
    continuousOn_finsetSum (Finset.univ : Finset Spatial) fun i _ =>
    (continuous_q hw j.succ i.succ 0 0).mul ((R.C.smooth_k j i).mdifferentiable.continuous.continuousOn)

theorem continuous_remainder (hw : ContinuousFieldOn R W D) : ContinuousOn (remainder R W) D :=
  continuousOn_finsetSum (Finset.univ : Finset Spatial) fun j _ =>
    continuousOn_finsetSum (Finset.univ : Finset Spatial) fun i _ =>
    (continuous_q hw j.succ i.succ 0 0).mul
      ((R.potential.smooth_error R.C j 0 i.succ).mdifferentiable.continuous.continuousOn)

theorem continuous_term (hw : ContinuousFieldOn R W D) (a i : Spatial) :
    ContinuousOn (term R W a i) D :=
  continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun m _ =>
    (continuous_q hw j.succ i.succ 0 0).mul (continuousOn_const.mul
      ((R.potential.smooth_phi R.C m a 0 i.succ).mdifferentiable.continuous.continuousOn))

end Curvature.Regional
