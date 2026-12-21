import Curvature.Registration.Prefix.Source.Bulk
import Curvature.Registration.Prefix.Slots.Leading

/-!
# Summing represented derivatives without separating the four directions

For each fixed potential entry, `angular` supplies the full contraction
before summing coefficient costs over the spatial words. Their number
at order n is 3^n. The simultaneous representation in the terminal
data is sufficient for every multiplier.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.Source

open Extension.Classical (Choices Setup)
open Family (Base)
open Commute (Word)
open WeylArray (sign)
open Jets (Atoms atomEntry)
open Slots (Index atom lead)

variable {cfg : Choices} {s : Setup cfg} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A) {j n : ℕ} {D : ℕ → ℝ} {C : ℝ}
    (H : Atoms I j D C) (hn : n < j)

def leadingCost (j : ℕ) (B C : ℝ) :=
  ENNReal.ofReal B * ENNReal.ofReal (4*π) * (3^j * ENNReal.ofReal C)

theorem leadingCost_finite (j : ℕ) (B C : ℝ) :
    leadingCost j B C < ⊤ := by unfold leadingCost; finiteness

theorem atom_cost :
    ∑ k : Index n, (H.rep n hn k.1 k.2).coefficient.budget ≤
      3^j * (ENNReal.ofReal C * ENNReal.ofReal (D (n+1))) := by
  rw [Fintype.sum_prod_type,← ENNReal.ofReal_mul H.pos.le]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ => H.cost n hn l)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Terminal.Word,Spatial,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hn.le) _

variable (l : Word) (b c d : Slot)

def contract (R : UnitSlab true) (l : Word) (b c d : Slot) (f : Slot → R.M → ℝ) (p : R.M) :=
  ∑ i, multiplier R l b c d i p * f i p

theorem contract_lead (U : Index n → ℝ) (p : I.cap.R.M) :
    contract I.cap.R l b c d (fun i => lead U i I.cap.R) p =
      ∑ k, U k * directional I (atomEntry I k.1 k.2) (multiplier I.cap.R l b c d) p := by
  simp only [contract,lead,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    directional]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
    change _ * (U k * Connection.D (𝓡∂ 4) (I.cap.R.C.e i) (atomEntry I k.1 k.2) p) = _
    ring

include H hn in
theorem leading {B : ℝ} {U : Index n → ℝ} (hU : ∀ k, |U k| ≤ B) :
    Bound (measure I) (contract I.cap.R l b c d (fun i => lead U i I.cap.R))
      (leadingCost j B C * (ENNReal.ofReal (D (n+1)) * I.Gq l.length)) := by
  let T (k : Index n) := directional I (atomEntry I k.1 k.2) (multiplier I.cap.R l b c d)
  let a (k : Index n) := (H.rep n hn k.1 k.2).coefficient.budget
  have ht (k : Index n) : Bound (measure I) (T k)
      (ENNReal.ofReal (4*π) * a k * I.Gq l.length) := by
    refine ⟨?_,angular l b c d I (H.rep n hn k.1 k.2)⟩
    unfold T
    exact continuous_finsetSum _ fun i _ => (((Slots.atom_smooth k).d i I.cap.R).mdifferentiable.continuous).mul
      (multiplier_cont ..)
  have he (k : Index n) : Bound (measure I) (fun p => U k * T k p)
      (ENNReal.ofReal B * (ENNReal.ofReal (4*π) * a k * I.Gq l.length)) := by
    apply ((ht k).scale (U k)).mono
    rw [← ofReal_norm,Real.norm_eq_abs]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hU k)) _
  refine ((Bound.sum he).congr (fun p => (contract_lead I l b c d U p).symm)).mono ?_
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
  have hh : ∑ k, a k ≤ 3^j * (ENNReal.ofReal C * ENNReal.ofReal (D (n+1))) :=
    atom_cost I H hn
  refine (mul_le_mul_right (mul_le_mul_left (mul_le_mul_right hh _) _) _).trans_eq ?_
  unfold leadingCost
  ac_rfl

end Curvature.Registration.Prefix.Source
