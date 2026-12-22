import Curvature.Initial.RowDecomposition.Basic

/-!
# Surviving symbol powers in a separated row

Sum the two entries of the grade identity before grouping factors.
Each differentiated symbol consumes one power of D. The remaining
products are controlled by E + εD even if E vanishes.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowDecomposition
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)
open RowFields (weight factor low high scaled frozen increment side symbol)
open CapIncrements (evaluate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

def used : Kind → ℕ
  | geo => 0
  | sym => 1

theorem grade_sum (s : Side) (k : Kind) :
    (Rows.grade s k).1 + (Rows.grade s k).2 = used k := by
  cases s <;> cases k <;> rfl

variable (P : Pair)

theorem size_nonneg : 0 ≤ size P :=
  add_nonneg P.nonneg (mul_nonneg P.ε_pos.le (zero_le_one.trans P.size))

theorem D_nonneg : 0 ≤ P.D := zero_le_one.trans P.size

theorem paid (k : Kind) : P.D^(1-used k) * weight P k ≤ size P := by
  cases k
  · rw [used,Nat.sub_zero,pow_one,weight,mul_comm]
    exact le_add_of_nonneg_left P.nonneg
  rw [used,Nat.sub_self,pow_zero,one_mul,weight]
  exact le_add_of_nonneg_right (mul_nonneg P.ε_pos.le (D_nonneg P))

variable {b : Rows.Grade}

theorem one_power {s : Side} {a : High}
    (h : b + (Rows.Piece.second s a).count = (1,1)) :
    P.D ^ b.1 * P.D ^ b.2 * weight P a.kind ≤ bulkSize P := by
  have ht := grade_sum s a.kind
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Rows.Piece.count,Prod.fst_add,Prod.snd_add] at h₁ h₂
  have hb : b.1 + b.2 = 1 + (1-used a.kind) := by
    have hu : used a.kind ≤ 1 := by cases a.kind <;> simp [used]
    omega
  rw [← pow_add,hb,pow_add,pow_one,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (paid P _) (D_nonneg P)).trans
    (le_add_of_nonneg_right (sq_nonneg _))

theorem two_power {s t : Side} {i j : Low}
    (h : b + (Rows.grade s i.kind + Rows.grade t j.kind) = (1,1)) :
    P.D ^ b.1 * P.D ^ b.2 * (weight P i.kind * weight P j.kind) ≤ size P ^ 2 := by
  have ht := grade_sum s i.kind
  have hs := grade_sum t j.kind
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_add,Prod.snd_add] at h₁ h₂
  have hb : b.1 + b.2 = (1-used i.kind) + (1-used j.kind) := by
    have hi : used i.kind ≤ 1 := by cases i.kind <;> simp [used]
    have hj : used j.kind ≤ 1 := by cases j.kind <;> simp [used]
    omega
  rw [← pow_add,hb,pow_add,mul_mul_mul_comm,sq]
  exact mul_le_mul (paid P _) (paid P _)
    (mul_nonneg (pow_nonneg (D_nonneg P) _) (RowFields.weight_nonneg P _)) (size_nonneg P)

theorem same_power {s : Side} {i j : Low}
    (h : b + (Rows.Piece.same s i j).count = (1,1)) :
    P.D ^ b.1 * P.D ^ b.2 * (weight P i.kind * weight P j.kind) ≤ bulkSize P :=
  (two_power P (s := s) (t := s) (i := i) (j := j) h).trans
    (le_add_of_nonneg_left (mul_nonneg (D_nonneg P) (size_nonneg P)))

theorem cross_power {i j : Low}
    (h : b + (Rows.Piece.cross i j).count = (1,1)) :
    P.D ^ b.1 * P.D ^ b.2 * (weight P i.kind * weight P j.kind) ≤ bulkSize P :=
  (two_power P (s := left) (t := right) (i := i) (j := j) h).trans
    (le_add_of_nonneg_left (mul_nonneg (D_nonneg P) (size_nonneg P)))

end Curvature.Initial.RowDecomposition
