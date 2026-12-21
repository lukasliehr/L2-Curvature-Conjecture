import Curvature.Einstein.Filled.Initial
import Curvature.Einstein.Filled.Ordered

/-!
# Choosing the high-order estimates before the family

Theorem 27.57. The constant at jet (i,j) only uses the two budget
entries B₂ and B_q, where q = max(2,⌈j⌉+i-1). The bound is uniform
also when neither budget is attained.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.Filled

open Extension.Ball.Density (D₁)
open Weighted (MemWeighted MemSobolev)
open CanonicalSlab (initial inputSize)
open Iteration (size AllOrders Domain)

structure Data (Λ M : ℝ) (B : ℕ → ℝ) (h k : ConstraintFields.Field) : Prop where
  patch : ConstraintFields.Patch univ h k
  bounds : ∀ x, Weighted.TensorChange.Comparable (h x) Λ⁻¹ Λ
  weighted : MemWeighted ⊤ 2 (-1/2) (deviation h)
  second : MemWeighted ⊤ 1 (-3/2) k
  gradient : ∀ m : ℕ, MemSobolev ⊤ m (D₁ h)
  velocity : ∀ m : ℕ, MemSobolev ⊤ m k
  cap : weightedSize h k ≤ M
  size : ∀ m : ℕ, inputSize m h k ≤ B m

variable {Λ M B₂ : ℝ} {B : ℕ → ℝ} {h k : ConstraintFields.Field}

theorem Data.low (d : Data Λ M B h k) : Datum Λ h k :=
  ⟨d.patch,d.bounds,d.weighted,d.second,d.gradient 2,d.velocity 2⟩

theorem Data.N_le (d : Data Λ M B h k) (he : B 2 = B₂) : N h k ≤ M+B₂ :=
  add_le_add d.cap ((d.size 2).trans_eq he)

def Costs (Λ : ℝ) (D : ℕ → ℝ) : Prop :=
  (∀ r, 0 < D r) ∧ ∀ r, 2 ≤ r → ∀ h k, ConstraintFields.Patch univ h k →
    (∀ x, Weighted.TensorChange.Comparable (h x) Λ⁻¹ Λ) →
    MemSobolev ⊤ r (D₁ h) → MemSobolev ⊤ r k →
    MemSobolev ⊤ r (initial h k) ∧
      Iteration.size r (initial h k) ≤ D r * (1 + inputSize 2 h k)^r * inputSize r h k

theorem costs (hΛ : 1 ≤ Λ) : ∃ D, Costs Λ D := by
  choose D hD hd using fun (r : ℕ) (hr : 2 ≤ r) => CanonicalSlab.canonical_state hΛ hr
  refine ⟨fun r => if hr : 2 ≤ r then D r hr else 1,fun r => ?_,fun r hr => ?_⟩
  · dsimp only
    split
    · exact hD _ _
    · exact zero_lt_one
  · dsimp only
    rw [dif_pos hr]
    exact hd r hr

namespace Data
variable (d : Data Λ M B h k) {D : ℕ → ℝ}
include d

theorem estimate (hd : Costs Λ D) (he : B 2 = B₂) {r : ℕ} (hr : 2 ≤ r) :
    MemSobolev ⊤ r (initial h k) ∧
    Iteration.size r (initial h k) ≤ D r * (1+B₂)^r * B r := by
  obtain ⟨hm,hb⟩ := hd.2 r hr _ _ d.patch d.bounds (d.gradient r) (d.velocity r)
  have hl := (d.size 2).trans_eq he
  have hn := CanonicalSlab.inputSize_nonneg 2 h k
  refine ⟨hm,hb.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hl _) _) (hd.1 _).le) (d.size r) (CanonicalSlab.inputSize_nonneg _ _ _)
      (mul_nonneg (hd.1 _).le (pow_nonneg (by linarith) _))

theorem all_orders (hd : Costs Λ D) : AllOrders (initial h k) := fun m =>
  ((d.estimate hd rfl (le_max_left 2 m)).1).lower_order (le_max_right _ _)

end Data

def required (i : ℕ) (j : ℝ) := max 2 (⌈j⌉₊+i-1)

def highCost (D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (B₂ : ℝ) (i : ℕ) (j b : ℝ) :=
  let q := required i j
  2^(⌈j⌉₊+i) * Ordered.bound (fun k m => C k m * (D q * (1+B₂)^q * b)) i ⌈j⌉₊

def rates (D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (B₂ : ℝ) (B : ℕ → ℝ) (k m : ℕ) :=
  let q := max 2 (m+k)
  C k m * (D q * (1+B₂)^q * B q)

theorem rates_high (D : ℕ → ℝ) (C : ℕ → ℕ → ℝ) (B₂ : ℝ) (B : ℕ → ℝ) (i : ℕ) (j : ℝ) :
    2^(⌈j⌉₊+i) * Ordered.bound (rates D C B₂ B) i ⌈j⌉₊ =
      highCost D C B₂ i j (B (required i j)) := by
  unfold highCost Ordered.bound
  dsimp only
  apply congrArg (_ * ·)
  apply Finset.sup'_congr _ rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  have he : max 2 (⌈j⌉₊+i-1-k+k) = required i j := by unfold required; omega
  unfold rates
  rw [he]

end Curvature.Einstein.Filled
