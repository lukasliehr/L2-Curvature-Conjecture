import Curvature.Initial.SpatialRemainders.Test

/-!
# Smooth drift on the equation domain

For `st:fd096-2:spatial-remainders` and its use in the smaller
cylinder, the drift may grow linearly in the high derivative at
order two. At every later order it has a uniform bound.
-/

open Filter Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SpatialRemainders.Graph
open Parabolic.Interior (Event D)
open Parabolic.Interior.Mixed (second_eq norm_le)

variable {p : Graph} {A : MatrixCoef} {F : Coef}

theorem Equation.matrix_smooth (h : p.Equation A F) : ContDiffOn ℝ ∞ (p.matrix A) p.Ω :=
  h.matrix.comp p.graph_smooth (fun _ hx => p.into _ hx)

theorem Equation.V_smooth (h : p.Equation A F) : ContDiffOn ℝ ∞ (p.V A F) p.Ω := by
  refine (contDiffOn_piLp 2).mpr fun a => ?_
  have hd (i j : Fin 2) : ContDiffOn ℝ ∞ (fun x => D (D p.r) x i j) p.Ω :=
    (p.second_smooth i j).congr fun _ hx => second_eq p.opened p.smooth hx i j
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (p.eval_smooth (p.der_smooth (h.entry_smooth i j) (P a))).mul (hd i j)).add
      (p.eval_smooth (p.der_smooth h.source (P a)))

def driftCost (K L : ℝ) := 2 * (4 * L * K + L)

private theorem pair {f : Fin 2 → ℝ} {a : ℝ} (h : ∀ i, |f i| ≤ a) : |∑ i, f i| ≤ 2*a := by
  rw [Fin.sum_univ_two,two_mul]
  exact (abs_add_le ..).trans (add_le_add (h 0) (h 1))

theorem Test.drift_bound {x : Event} {m : ℕ} {K L η : ℝ}
    (h : p.Test A F x m K L η) (hm : 2 ≤ m) (hk : 1 ≤ K) (hl : 1 ≤ L) :
    ‖p.V A F x‖ ≤ driftCost K L * (1 + if m = 2 then ‖p.array m x‖ else 0) := by
  let G := 1 + if m = 2 then ‖p.array m x‖ else 0
  have hg : 1 ≤ G := by unfold G; split <;> simp
  have he (i j : Fin 2) : |D (D p.r) x i j| ≤ K * G := by
    rw [second_eq p.opened p.smooth h.inside]
    refine ((h.point hm hk hl).second_estimate [] i j (by simp; omega)).trans
      (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hk))
    change rate m η ‖p.array m x‖ ‖D (p.array m) x‖ 2 ≤ G
    rcases hm.eq_or_lt with he|he
    · subst m
      simp [rate,G]
    rw [rate,if_pos he]
    exact h.size.2.trans hg
  have hc {f : Coef} (hf : Good (p.graph x) m L f) (a : Fin 2) :
      |p.eval (der (P a) f) x| ≤ L :=
    (hf.next (Or.inr (Or.inr ⟨a,rfl⟩)) (by omega : 0 < m)).value
  have hb (a i j : Fin 2) :
      |p.eval (der (P a) (entry A i j)) x * D (D p.r) x i j| ≤ L * (K * G) := by
    rw [abs_mul]
    exact mul_le_mul (hc ((h.tests hm hk hl).matrix i j) a) (he i j) (abs_nonneg _)
      (zero_le_one.trans hl)
  have hu (a : Fin 2) : ‖p.V A F x a‖ ≤ 2 * (2 * (L * (K * G))) + L * G := by
    rw [Real.norm_eq_abs]
    exact (abs_add_le ..).trans (add_le_add (pair fun i => pair (hb a i))
      ((hc (h.tests hm hk hl).source a).trans (le_mul_of_one_le_right (zero_le_one.trans hl) hg)))
  refine (norm_le _ hu).trans_eq ?_
  rw [Fintype.card_fin,Nat.cast_ofNat,driftCost]
  unfold G
  ring

end Curvature.Initial.SpatialRemainders.Graph
