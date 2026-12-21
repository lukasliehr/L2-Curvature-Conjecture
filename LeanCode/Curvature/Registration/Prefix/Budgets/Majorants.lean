import Curvature.Registration.Prefix.HarmonicCap

/-!
# Majorants on the selected harmonic patch

Part (1) of `st:fd195-2:budgets`. The real sequence is defined
once for every order. The size of each physical patch is needed only
at the corresponding order. Multiplication by the family constant
commutes with the product estimate even with arbitrarily many
zero indices.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Extension.Classical (Choices Setup)
universe u v w z a b

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow.{u,v,w,z} K v₀} {A : SignedReference.{a,b} s cStar Cext M η}
    (I : Base W F A) (B : Terminal.Bounds.{a,b,z,z,v,w} A.normalized)
attribute [local instance] Temporal.Space.leaf_countable

def majorant := Terminal.majorant A.normalized I.joinedPair
def budget (p : ℕ) := ENNReal.ofReal F.C' * I.majorant p
def Dq (p : ℕ) := (I.budget p).toReal

theorem majorant_zero : I.majorant 0 = ENNReal.ofReal η := rfl
theorem majorant_lower (p : ℕ) : ENNReal.ofReal η ≤ I.majorant p :=
  Terminal.majorant_lower _ _ _
theorem majorant_mono : Monotone I.majorant := Terminal.majorant_mono _ _

theorem majorant_le_budget (p : ℕ) : I.majorant p ≤ I.budget p :=
  le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr F.C'_ge)

theorem budget_mono : Monotone I.budget :=
  fun _ _ h => mul_le_mul_right (I.majorant_mono h) _

theorem Dq_zero : I.Dq 0 = F.C' * η := by
  have hc : 0 ≤ F.C' := zero_le_one.trans F.C'_ge
  rw [Dq,budget,I.majorant_zero,← ENNReal.ofReal_mul hc,
    ENNReal.toReal_ofReal (mul_nonneg hc A.size.1.le)]

include B

theorem majorant_finite (p : ℕ) : I.majorant p < ⊤ := B.finite I.joinedPair p

theorem budget_finite (p : ℕ) : I.budget p < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (I.majorant_finite B p)

theorem ofReal_Dq (p : ℕ) : ENNReal.ofReal (I.Dq p) = I.budget p :=
  ENNReal.ofReal_toReal (I.budget_finite B p).ne

theorem Dq_mono : Monotone I.Dq :=
  fun _ j h => ENNReal.toReal_mono (I.budget_finite B j).ne (I.budget_mono h)

theorem Dq_lower (p : ℕ) : F.C' * η ≤ I.Dq p := I.Dq_zero.symm.trans_le
  (I.Dq_mono B (Nat.zero_le p))

theorem majorant_bound (p : ℕ) :
    I.majorant p ≤ ENNReal.ofReal (B.b p) * (I.H p + ENNReal.ofReal η) := by
  rcases Nat.eq_zero_or_pos p with rfl|hp
  · rw [I.majorant_zero]
    exact le_add_self.trans (le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (B.one_b 0)))
  · exact (B.cap W.harmonicCap I.y (I.harmonic_test hp) I.joinedPair I.produces).1

theorem Dq_bound (p : ℕ) :
    I.Dq p ≤ F.C' * B.b p * ((I.H p).toReal + η) := by
  have hc : 0 ≤ F.C' := zero_le_one.trans F.C'_ge
  have hb : 0 ≤ B.b p := zero_le_one.trans (B.one_b p)
  have he := mul_le_mul_right (I.majorant_bound B p) (ENNReal.ofReal F.C')
  rw [← mul_assoc,← ENNReal.ofReal_mul hc] at he
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨(I.H_finite p).ne,ENNReal.ofReal_ne_top⟩)) he
  rw [ENNReal.toReal_mul (a := ENNReal.ofReal (F.C' * B.b p)),ENNReal.toReal_ofReal (mul_nonneg hc hb),
    ENNReal.toReal_add (I.H_finite p).ne ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal A.size.1.le] at hn
  exact hn

theorem majorant_product {j : ℕ} (hj : 1 ≤ j) :
    Terminal.ProductBound I.majorant (B.L j) η j :=
  (B.cap W.harmonicCap I.y (I.harmonic_test hj) I.joinedPair I.produces).2

theorem budget_product {j : ℕ} (hj : 1 ≤ j) :
    Terminal.ProductBound I.budget (B.L j) (F.C' * η) j := by
  intro k hk p hp
  have hc : 0 ≤ F.C' := zero_le_one.trans F.C'_ge
  rw [ENNReal.ofReal_mul hc,mul_pow]
  unfold budget
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  refine (mul_le_mul_right (I.majorant_product B hj k hk p hp) _).trans_eq ?_
  have hpow (x : ℝ≥0∞) : x ^ k = x ^ (k-1) * x := by rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [hpow]
  ac_rfl

theorem Dq_product {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (hk : 1 ≤ k)
    (p : Fin k → ℕ) (hp : (∑ i, p i) ≤ j) :
    (∏ i, I.Dq (p i)) ≤ B.L j * (F.C'*η)^(k-1) * I.Dq (∑ i, p i) := by
  have hη : 0 ≤ F.C'*η := mul_nonneg (zero_le_one.trans F.C'_ge) A.size.1.le
  have hL : 0 ≤ B.L j := zero_le_one.trans (B.one_L j)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    (I.budget_finite B _).ne) (I.budget_product B hj k hk p hp)
  rw [ENNReal.toReal_prod,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hη,ENNReal.toReal_ofReal hL] at h
  exact h

end Family.Base
end Curvature.Registration
