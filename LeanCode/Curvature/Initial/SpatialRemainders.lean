import Curvature.Initial.SpatialRemainders.Drift

/-!
# Remainders after spatial differentiation

Lemma 72.20, `st:fd096-2:spatial-remainders`. A recursive product
estimate and the chain rule on single coordinate derivatives count
the same allocations as the partition expansion. This gives one
constant for both orders before the graph and point are chosen.
The final estimate also uses the exact array shapes of the interior
maximum argument.
-/

open Filter Set
open scoped ContDiff
noncomputable section

namespace Curvature.Initial.SpatialRemainders
open Parabolic.Interior (Event D)
open Parabolic.Interior.Mixed (count count_nonneg norm_le)
open Parabolic.Graph (Plane)
open Parabolic.Interior

def constant (m : ℕ) (K L : ℝ) :=
  1 + (count (m-1) + count m) * |totalCost m K L|

theorem one_le_constant (m : ℕ) (K L : ℝ) : 1 ≤ constant m K L :=
  le_add_of_nonneg_right (mul_nonneg (add_nonneg (count_nonneg _) (count_nonneg _))
    (abs_nonneg _))

theorem flag_eq (m : ℕ) : flag m = 0 ∨ flag m = 1 := by unfold flag; split <;> simp

namespace Graph
variable (p : Graph) {x : Event} {m : ℕ} {K L η : ℝ} {A : MatrixCoef} {F : Coef}

theorem L_succ (n : ℕ) (A : Mixed.MatrixField) (V : Event → Plane) (hx : x ∈ p.Ω) :
    ‖Parabolic.Interior.L A V (p.array (n+1)) x‖ =
      ‖Parabolic.Interior.L A V (D (p.array n)) x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [p.L_entry A V hx,p.LD_entry A V hx]
  change ‖Parabolic.Interior.L A V (J (List.ofFn (Fin.cons i a)) p.r) x‖^2 = _
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero]
  rfl

namespace Test
variable {p} (h : p.Test A F x m K L η) (e : p.Equation A F) (hm : 2 ≤ m)
    (hk : 1 ≤ K) (hl : 1 ≤ L)
include h e hm hk hl

theorem at_order (j : ℕ) (hj : j = m-1 ∨ j = m) :
    ‖Parabolic.Interior.L (p.matrix A) (p.V A F) (p.array j) x‖ ≤
      constant m K L * SpatialRemainders.target m η ‖p.array m x‖ ‖D (p.array m) x‖ j := by
  let q := h.point hm hk hl
  have he : count j ≤ count (m-1) + count m := by
    rcases hj with rfl|rfl
    · exact le_add_of_nonneg_right (count_nonneg _)
    · exact le_add_of_nonneg_left (count_nonneg _)
  have hc : count j * totalCost m K L ≤ constant m K L :=
    (mul_le_mul he (le_abs_self _) q.cost_nonneg
      (add_nonneg (count_nonneg _) (count_nonneg _))).trans (le_add_of_nonneg_left zero_le_one)
  refine le_trans (b := count j * (totalCost m K L * SpatialRemainders.target m η ‖p.array m x‖
      ‖D (p.array m) x‖ j)) (norm_le _ (fun a => ?_)) ?_
  · rw [p.L_entry _ _ h.inside,Real.norm_eq_abs]
    have ha := q.estimate e (h.tests hm hk hl) (List.ofFn a) (by simp; omega) (by simp; omega)
    rw [List.length_ofFn] at ha
    exact ha
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (q.nonneg_target j)

theorem low_order :
    ‖Parabolic.Interior.L (p.matrix A) (p.V A F) (p.array (m-1)) x‖ ≤
      constant m K L * (η + ‖p.array m x‖) := by
  simpa only [SpatialRemainders.target,if_pos (show m-1 < m by omega)] using
    h.at_order e hm hk hl (m-1) (Or.inl rfl)

theorem high_order :
    ‖Parabolic.Interior.L (p.matrix A) (p.V A F) (p.array m) x‖ ≤ constant m K L *
      ((1 + flag m * ‖p.array m x‖) * ‖D (p.array m) x‖ +
        η + ‖p.array m x‖ + flag m * ‖p.array m x‖^3) := by
  simpa only [SpatialRemainders.target,if_neg (lt_irrefl m)] using h.at_order e hm hk hl m (Or.inr rfl)

theorem interior :
    let u := p.array (m-1)
    ‖Parabolic.Interior.L (p.matrix A) (p.V A F) u x‖ ≤
      constant m K L * (η + ‖D u x‖) ∧
    ‖Parabolic.Interior.L (p.matrix A) (p.V A F) (D u) x‖ ≤ constant m K L *
      ((1 + flag m * ‖D u x‖) * ‖D (D u) x‖ + η + ‖D u x‖ + flag m * ‖D u x‖^3) := by
  cases m with
  | zero => omega
  | succ n =>
    simpa only [Nat.succ_sub_one,p.L_succ n _ _ h.inside,p.array_succ n h.inside,
      p.D_succ n h.inside] using! And.intro (h.low_order e hm hk hl) (h.high_order e hm hk hl)

end Test
end Graph

theorem spatial_remainders {m : ℕ} {K L : ℝ} (hm : 2 ≤ m) (hk : 1 ≤ K) (hl : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Graph) (A : MatrixCoef) (F : Coef), p.Equation A F →
      ∀ (x : Event) (η : ℝ), p.Test A F x m K L η →
      let H := ‖p.array m x‖
      ‖Parabolic.Interior.L (p.matrix A) (p.V A F) (p.array (m-1)) x‖ ≤ C * (H + η) ∧
      ‖Parabolic.Interior.L (p.matrix A) (p.V A F) (p.array m) x‖ ≤
        C * ((1 + flag m * H) * ‖D (p.array m) x‖ + flag m * H^3 + H + η) := by
  refine ⟨_,one_le_constant m K L,fun p A F e x η h => ?_⟩
  dsimp only
  constructor
  · rw [add_comm]
    exact h.low_order e hm hk hl
  · exact (h.high_order e hm hk hl).trans_eq (by ring)

end Curvature.Initial.SpatialRemainders
