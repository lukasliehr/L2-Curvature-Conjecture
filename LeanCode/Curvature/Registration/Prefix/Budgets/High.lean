import Curvature.Registration.Prefix.Budgets.Smooth
import Curvature.Registration.Prefix.Budgets.Morrey

/-!
# Supremum of the full connection array

Apply the ball estimate to all words of a fixed length. Prepending
one direction is a bijection of index sets, so the complete array of
frame derivatives has the length of the next ordered array. The
time supremum can be taken over every slice before passing to the
mixed norm.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
open Extension.Classical.Interior.Holder (ballConstant ballConstant_nonneg)
open Connection (Mat)
open Curvature.Terminal

namespace UnitSlab

variable (R : UnitSlab true) {ι : Type*} [Fintype ι]

def prepend (p : ℕ) (ι : Type*) : (Spatial × Word p × ι) ≃ (Word (p+1) × ι) where
  toFun i := (Fin.cons i.1 i.2.1,i.2.2)
  invFun j := (j.1 0,Fin.tail j.1,j.2)
  left_inv := by rintro ⟨_,_,_⟩; simp
  right_inv := by rintro ⟨_,_⟩; simp

theorem ordered_derivative (p : ℕ) (U : ι → R.M → Mat) (t : R.J) (q : ℝ≥0∞) :
    R.arraySize (R.d (Orders.ordered R p U)) t q =
      R.arraySize (Orders.ordered R (p+1) U) t q := by
  apply eLpNorm_congr_ae
  refine .of_forall fun x => ?_
  unfold Function.comp arrayLength
  apply congrArg Real.sqrt
  rw [← Equiv.sum_comp (prepend p ι)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with ⟨k,w,a⟩
  simp only [prepend,Equiv.coe_fn_mk,Orders.ordered_succ,Fin.cons_zero,Fin.tail_cons]

end UnitSlab

universe u v w z a b
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Family.Base W F A) (B : Terminal.Bounds.{a,b,z,z,v,w} A.normalized)

namespace Prefix

def highCost (F : FamilyConstants) :=
  ballConstant F.R₂ * (F.Λ ^ (1/4:ℝ) + √F.Λ * F.Λ ^ (1/4:ℝ))

theorem highCost_nonneg (F : FamilyConstants) : 0 ≤ highCost F := by
  have := ballConstant_nonneg F.R₂_pos
  have := F.Λ_pos
  unfold highCost
  positivity

def orderCost (C : ℕ → ℝ) (j : ℕ) := ∑ p ∈ Finset.range (j+1), C p

theorem le_orderCost {j p : ℕ} (hp : p ≤ j) :
    B.C p ≤ orderCost B.C j :=
  Finset.single_le_sum (f := B.C) (fun k _ => zero_le_one.trans (B.one_C k))
    (Finset.mem_range.mpr (by omega))

theorem orderCost_ge (j : ℕ) : 1 ≤ orderCost B.C j :=
  (B.one_C 0).trans (le_orderCost B (Nat.zero_le _))

def coefficientCost (F : FamilyConstants) (C : ℕ → ℝ) (j : ℕ) :=
  (1 + highCost F) * orderCost C j

theorem coefficientCost_ge (F : FamilyConstants) (j : ℕ) :
    orderCost B.C j ≤ coefficientCost F B.C j :=
  le_mul_of_one_le_left (zero_le_one.trans (orderCost_ge B j))
    (le_add_of_nonneg_right (highCost_nonneg _))

end Prefix

namespace Family.Base

open Prefix

theorem uniform_high {p j : ℕ} (hj : p+1 ≤ j) :
    I.cylinderSize (Orders.ordered I.cap.R p I.cap.R.C.A) ⊤ ≤
      ENNReal.ofReal (highCost F) * (ENNReal.ofReal (orderCost B.C j) * I.budget (p+1)) := by
  let R := I.cap.R
  let U := Orders.ordered R p R.C.A
  let N := ENNReal.ofReal (orderCost B.C j) * I.budget (p+1)
  have hn : N < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (I.budget_finite B _)
  have h₁ (t : R.J) : R.arraySize U t 6 ≤ N :=
    (I.ordered_size B p t).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (le_orderCost B (by omega))) (I.budget_mono (Nat.le_succ p)))
  have h₂ (t : R.J) : R.arraySize (R.d U) t 6 ≤ N := by
    rw [show U = Orders.ordered R p R.C.A from rfl,R.ordered_derivative]
    exact (I.ordered_size B (p+1) t).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_orderCost B hj)) _)
  unfold cylinderSize
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_restrict_mem (show MeasurableSet SpatialCap.times from measurableSet_Icc)]
    with t ht
  rw [enorm_eq_self,eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have h := I.array_pointwise ⟨t,ht⟩ U (R.full_smooth.ordered p) hx hn hn (h₁ _) (h₂ _)
  refine h.trans_eq ?_
  have hΛ := F.Λ_pos
  have hB := ballConstant_nonneg F.R₂_pos
  unfold highCost N
  rw [ENNReal.ofReal_mul hB,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),mul_assoc,add_mul,mul_assoc]

theorem uniform_top {p j : ℕ} (hj : p+1 ≤ j) :
    I.cylinderSize (Orders.ordered I.cap.R p (I.cap.R.dt I.cap.R.C.spatialA)) 6 +
      I.cylinderSize (Orders.ordered I.cap.R p I.cap.R.C.A) ⊤ ≤
    ENNReal.ofReal (coefficientCost F B.C j * I.Dq (p+1)) := by
  have hc : 0 ≤ orderCost B.C j := zero_le_one.trans (orderCost_ge B j)
  have hd := highCost_nonneg F
  have hh := (I.time_ordered_cylinder B p).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_orderCost B hj)) _)
  refine (add_le_add hh (I.uniform_high B hj)).trans_eq ?_
  rw [coefficientCost,ENNReal.ofReal_mul (by positivity),I.ofReal_Dq B,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add zero_le_one hd,ENNReal.ofReal_one,
    mul_assoc,add_mul,one_mul]

end Family.Base
end Curvature.Registration
