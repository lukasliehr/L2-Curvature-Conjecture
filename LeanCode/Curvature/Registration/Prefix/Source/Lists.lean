import Curvature.Registration.Prefix.Commute
import Curvature.Registration.Prefix.Source.Skew
import Curvature.Registration.Prefix.Source.Action

/-!
# Both commuted lists with a single physical factor

In the product list, exchange the two factors first if the
chosen prefix has length zero and the total order is positive.
The algebraic factor-three identity is applied to Weyl blocks
at each point before the represented expansion. The action list
already has a free contracted slot of strictly positive order.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Family (Base)
open Commute (Word block pick opposite)
open WeylArray (lorentz metricSymP)
open Slots (jets)

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

def pairs (D : ℕ → ℝ) (n : ℕ) :=
  if n = 0 then term I D 0 0 else ∑ a ∈ Finset.range n, term I D (n-a) a

theorem term_le (D : ℕ → ℝ) {n s a : ℕ} (h : s + a = n) (hs : n = 0 ∨ 1 ≤ s) :
    term I D s a ≤ pairs I D n := by
  by_cases hn : n = 0
  · rw [pairs,if_pos hn,show s = 0 by omega,show a = 0 by omega]
  rw [pairs,if_neg hn,show s = n-a by omega]
  exact Finset.single_le_sum (f := fun a => term I D (n-a) a) (fun _ _ => zero_le)
    (Finset.mem_range.mpr (by omega))

def blockCost (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) :=
  ‖(-3:ℝ)‖ₑ * (projectCost * skewCost F ME j B C)

theorem blockCost_finite (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) :
    blockCost F ME j B C < ⊤ :=
  ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top projectCost_finite (skewCost_finite ..))

def listCost (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) (n : ℕ) :=
  2 ^ n * blockCost F ME j B C + actionCost n * freeCost F ME j B C

theorem listCost_finite (F : FamilyConstants) (ME : ℝ) (j : ℕ) (B C : ℝ) (n : ℕ) :
    listCost F ME j B C n < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by finiteness) (blockCost_finite ..),
    ENNReal.mul_lt_top (actionCost_finite n) (freeCost_finite ..)⟩

namespace Tests

variable {N : NormalizedInput s cStar Cext M η} {ι : Type*}
    {P : Family.Registered W F N.toSignedReference ι}
    {j : ℕ} {ηE ME : ℝ} {i : ι} {D : ℕ → ℝ} {B C : ℝ}
    (T : Tests N P i j ηE ME D B C) {n : ℕ} (hn : n < j)

include T hn

theorem product (J l : Word) (h : J.length + l.length = n)
    (a b c d : Slot) :
    Bound (measure (P.I i)) (fun p =>
      metricSymP lorentz (block (jets (P.I i).cap.R p) J) (block (jets (P.I i).cap.R p) l)
        a b c d) (blockCost F ME j B C * pairs (P.I i) D n) := by
  let R := (P.I i).cap.R
  have he (K L : Word) (hk : K.length + L.length = n) (hp : n = 0 ∨ 1 ≤ K.length) :
      Bound (measure (P.I i)) (fun p =>
        metricSymP lorentz (block (jets R p) K) (block (jets R p) L) a b c d)
          (blockCost F ME j B C * pairs (P.I i) D n) := by
    let V (p : R.M) := WeylArray.B (block (jets R p) K) (block (jets R p) L)
    have hv := Bound.project (U := V) (T.skew K L (by omega)) a b c d
    refine ((hv.scale (-3)).congr ?_).mono ?_
    · intro p
      rw [WeylArray.metricSymP_lorentz,WeylArray.factor_three
        (Slots.weyl R p K) (Slots.weyl R p L)]
      rfl
    · simp only [blockCost,mul_assoc]
      exact mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (term_le _ D hk hp) _) _) _
  by_cases hp : n = 0 ∨ 1 ≤ J.length
  · exact he J l h hp
  refine (he l J (by omega) (by omega)).congr fun p => ?_
  unfold metricSymP
  rw [add_comm]

theorem products (J : Word) (hJ : J.length = n) (a b c d : Slot) :
    Bound (measure (P.I i)) (fun p =>
      Commute.productList lorentz (jets (P.I i).cap.R p) J a b c d)
      (2^n * blockCost F ME j B C * pairs (P.I i) D n) := by
  have he (S : Fin J.length → Bool) :=
    T.product hn (pick J S) (pick J (opposite S)) ((Commute.pick_length J S).trans hJ) a b c d
  refine (Bound.uniform he).mono ?_
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,
    hJ,mul_assoc,le_refl]

theorem actions (J : Word) (hJ : J.length = n) (a b c d : Slot) :
    Bound (measure (P.I i)) (fun p =>
      Commute.actionList lorentz (jets (P.I i).cap.R p) [a,b,c,d] [] J)
      (actionCost n * freeCost F ME j B C * pairs (P.I i) D n) := by
  rw [mul_assoc]
  refine action_bound _ _ n ?_ J hJ a b c d
  intro l A Q h b c d a' b' c' d'
  refine (T.free l b c d A Q rfl (by omega) a' b' c' d').mono ?_
  exact mul_le_mul_right (term_le _ D (by omega) (by omega)) _

theorem lists (J : Word) (hJ : J.length = n) (a b c d : Slot) :
    Bound (measure (P.I i)) (fun p =>
      Commute.trace lorentz (jets (P.I i).cap.R p) (J ++ [a,b,c,d]))
      (listCost F ME j B C n * pairs (P.I i) D n) := by
  let R := (P.I i).cap.R
  rw [listCost,add_mul]
  refine ((T.products hn J hJ a b c d).add (T.actions hn J hJ a b c d)).congr ?_
  intro p
  have he := Prefix.Commute.commute R.C.atlas R.C.metric.toSmoothMetric isOpen_univ
    (fun q _ => R.cartan.vacuum q) (mem_univ p) (R.C.frame p) J a b c d
  rw [Slots.inverse_eq] at he
  exact he.symm

end Tests
end Curvature.Registration.Prefix.Source
