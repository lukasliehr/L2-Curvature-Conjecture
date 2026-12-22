import Curvature.Exterior.GraphLapse.Differentiated.Operator

/-!
# The lapse commutator is linear in the last derivative

In `st:fd094-1:graph-lapse` a nonempty coefficient subset
leaves at most q derivatives on the gradient term and at most
q+1 on the Hessian term. Bound each subset before summing.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Einstein (Mat)
open Interior (Space O)
open GraphJets (contract_le hessian_operator hessian_smooth subset_bound)
open Optical.JetProducts (jet term)
open Extension.Ball.Density (D₂)
open Optical.Partition (D)
open Sobolev (axis)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {r L K δ : ℝ} {a : Space → Mat 3} {b : Space → Space}
    {w : Space → ℝ} {z : Space} {q : ℕ}

private theorem lower {n : ℕ} (hn : n ≤ q+1) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (hu : jet q w z ≤ K*δ) :
    ‖iteratedFDeriv ℝ n w z‖ ≤ K * (δ + ‖iteratedFDeriv ℝ (q+1) w z‖) := by
  rw [mul_add]
  rcases Nat.eq_or_lt_of_le hn with rfl|hn'
  · exact le_add_of_nonneg_of_le (mul_nonneg (zero_le_one.trans hK) hδ)
      (le_mul_of_one_le_left (norm_nonneg _) hK)
  exact le_add_of_le_of_nonneg ((term (Nat.le_of_lt_succ hn')).trans hu) (by positivity)

theorem contribution_bound (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (ha : ContDiffOn ℝ ∞ a (O r)) (hb : ContDiffOn ℝ ∞ b (O r))
    (hw : ContDiffOn ℝ ∞ w (O r)) (hz : z ∈ O r)
    (ha' : jet q a z ≤ L) (hb' : jet q b z ≤ L) (hw' : jet q w z ≤ K*δ)
    (σ : Fin q → Fin 3) (S : Finset (Fin q))
    (hs : S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅) :
    ‖contribution a b w z Finset.univ (axis ∘ σ) S‖ ≤
      4*L*K*(δ + ‖iteratedFDeriv ℝ (q+1) w z‖) := by
  have hn := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1)
  have hc : S.card ≤ q := by simpa using Finset.card_le_univ S
  let T := Finset.univ \ S
  have ht : T.card < q := by
    rw [show T = Finset.univ \ S from rfl,Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  have h₁ := (subset_bound isOpen_ball ha hz σ S).trans ((term hc).trans ha')
  have h₂ := (subset_bound isOpen_ball hb hz σ S).trans ((term hc).trans hb')
  have hA := (subset_bound isOpen_ball (hessian_smooth isOpen_ball hw) hz σ T).trans
    ((hessian_operator isOpen_ball hw hz T.card).trans (mul_le_mul_of_nonneg_left
      (lower (by omega : T.card+2 ≤ q+1) hK hδ hw') (by norm_num)))
  have hB := subset_bound isOpen_ball (hw.fderiv_of_isOpen isOpen_ball
    (m := ∞) (by simp)) hz σ T
  rw [norm_iteratedFDeriv_fderiv] at hB
  have hB' := hB.trans (lower (by omega : T.card+1 ≤ q+1) hK hδ hw')
  have hL' := zero_le_one.trans hL
  unfold contribution
  refine (norm_add_le ..).trans ?_
  refine (add_le_add ((contract_le _ _).trans (mul_le_mul h₁ hA (norm_nonneg _) hL'))
    (((D T (axis ∘ σ) (fderiv ℝ w) z).le_opNorm _).trans
      (mul_le_mul hB' h₂ (norm_nonneg _) ((norm_nonneg _).trans hB')))).trans_eq ?_
  ring

theorem commutator_bound (hL : 1 ≤ L) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (ha : ContDiffOn ℝ ∞ a (O r)) (hb : ContDiffOn ℝ ∞ b (O r))
    (hw : ContDiffOn ℝ ∞ w (O r)) (hz : z ∈ O r)
    (ha' : jet q a z ≤ L) (hb' : jet q b z ≤ L) (hw' : jet q w z ≤ K*δ)
    (σ : Fin q → Fin 3) :
    ‖∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
        contribution a b w z Finset.univ (axis ∘ σ) S‖ ≤
      2^q*(4*L*K*(δ + ‖iteratedFDeriv ℝ (q+1) w z‖)) := by
  let I := (Finset.univ : Finset (Fin q))
  have hcard : ((I.powerset.erase ∅).card : ℝ) ≤ 2^q := by
    have hc := Finset.card_le_card (Finset.erase_subset (∅ : Finset (Fin q)) I.powerset)
    rw [Finset.card_powerset,show I.card = q by simp [I]] at hc
    exact_mod_cast hc
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum
    (contribution_bound hL hK hδ ha hb hw hz ha' hb' hw' σ)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end Curvature.Exterior.GraphLapse
