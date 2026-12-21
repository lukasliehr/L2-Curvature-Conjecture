import Curvature.Parabolic.Interior.Mixed.Finite
import Curvature.Parabolic.Interior

/-!
# Interior mixed derivatives from a pointwise bound

Lemma 21.21, `st:fd023-1:local-mixed`. The bound for time order t
and spatial word β uses coefficient and forcing derivatives only
through β.length + 2*t. The full Euclidean derivative array of
ordinary order n uses the common budget through order 2*n.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior.Mixed

variable {r R : ℝ} (hr : 0 < r) (hrR : r < R)
include hr hrR

/-- Uniform in the centre, η and all the fields. -/
theorem weighted (n : ℕ) (M B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Problem R M B n, ∀ x ∈ Q p.z r,
      ∀ l : Word, order l ≤ n → |jet l p.u x| ≤ C * p.η := by
  obtain ⟨C,hC,h⟩ := space_induction (M := M) hb hr hrR (le_refl n) (by
    intro j a b K ha hab hK
    obtain ⟨D,_,δ,hδ,he⟩ := Interior.estimate.{0} ha hab hK
    exact ⟨D,fun p ht => he ht (by rw [zero_mul]; exact hδ.1.le)⟩)
  obtain ⟨T,hT,ht⟩ := time_induction hr hrR.le hb hC h n
  exact ⟨T,hT,fun p x hx l hl => ht p x hx l hl (by unfold order at hl; omega)⟩

/-- In particular, differentiating once in time never requires a bound
on another time derivative at that same time order. -/
theorem mixed_word (M : ℝ) (K : ℕ → ℝ) (t j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Inputs R M K (j + 2*t), ∀ x ∈ Q p.z r,
      ∀ β : List (Fin 2), β.length ≤ j → |jet (mixed t β) p.u x| ≤ C * p.η := by
  obtain ⟨C,hC,h⟩ := weighted hr hrR (j + 2*t) M (budget K (j + 2*t)) (budget_nonneg ..)
  refine ⟨C,zero_lt_one.trans_le hC,fun p x hx β hβ => ?_⟩
  exact h p.problem x hx (mixed t β) (by rw [mixed_order]; omega)

theorem local_mixed (M : ℝ) (K : ℕ → ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Inputs R M K (2*n), ∀ x ∈ Q p.z r,
      (∀ l : Word, l.length ≤ n → |jet l p.u x| ≤ C * p.η) ∧
        ‖full n p.u x‖ ≤ C * p.η := by
  obtain ⟨C,hC,h⟩ := weighted hr hrR (2*n) M (budget K (2*n)) (budget_nonneg ..)
  let N := (Fintype.card (Fin n → Letter) : ℝ)
  refine ⟨max C (N*C),(zero_lt_one.trans_le hC).trans_le (le_max_left _ _),fun p x hx => ?_⟩
  have he (l : Word) (hl : l.length ≤ n) : |jet l p.u x| ≤ C * p.η :=
    h p.problem x hx l ((order_length l).trans (by omega))
  refine ⟨fun l hl => (he l hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) p.pos.le),
    (full_bound he).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) p.pos.le

end Curvature.Parabolic.Interior.Mixed
