import Curvature.Exterior.GraphJets.Differentiated.Labels
import Curvature.Exterior.GraphJets.Differentiated.Words

/-!
# Pointwise source for a differentiated maximal graph

For `st:fd094-1:graph-jets`, put exactly one derivative on the
coefficient to keep the highest remaining Hessian derivative. In
all other nonempty subsets, the height defect needs at most q
derivatives and retains its small amplitude.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (SpatialVector Mat)
open Interior (O J)
open Extension.Ball.Density (D₂)
open Optical.Partition (D)
open Sobolev (axis)
open Optical.JetProducts (jet nonneg term)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j q : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j)) (hz : z ∈ O (3/8))

include h ht hz

theorem word_equation (σ : Fin q → Fin 3) :
    J (A d Y t) 0 (word σ (u d Y t)) z =
      word σ (forcing d Y t) z - ∑ S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅,
        contract (D S (axis ∘ σ) (A d Y t) z)
          (D₂ (D (Finset.univ \ S) (axis ∘ σ) (u d Y t)) z) := by
  have he := (word_labels isOpen_ball (u_smooth h ht) σ).eventuallyEq_of_mem
    (isOpen_ball.mem_nhds hz)
  have he' : D₂ (word σ (u d Y t)) z = D₂ (D Finset.univ (axis ∘ σ) (u d Y t)) z := by
    rw [D₂,D₂,(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [J_contract,he',← J_contract,differentiated h ht hz,
    word_labels isOpen_ball (forcing_smooth h ht) σ hz]

private theorem subset_source (σ : Fin q → Fin 3) (S : Finset (Fin q))
    (hs : S ∈ (Finset.univ : Finset (Fin q)).powerset.erase ∅) :
    ‖contract (D S (axis ∘ σ) (A d Y t) z)
      (D₂ (D (Finset.univ \ S) (axis ∘ σ) (u d Y t)) z)‖ ≤
      3 * (‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ *
        ‖iteratedFDeriv ℝ (q+1) (u d Y t) z‖ + jet q (A d Y t) z * jet q (u d Y t) z) := by
  have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1)
  have he : (Finset.univ \ S).card = q - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hl : S.card ≤ q := by simpa using Finset.card_le_univ S
  have ha := subset_bound isOpen_ball (A_smooth h ht) hz σ S
  have hu := subset_hessian isOpen_ball (u_smooth h ht) hz σ (Finset.univ \ S)
  rw [he] at hu
  rw [mul_add]
  refine (contract_le _ _).trans ?_
  rcases Nat.eq_or_lt_of_le (show 1 ≤ S.card from hpos) with h₁|h₂
  · rw [← h₁,norm_iteratedFDeriv_one] at ha
    rw [show q - S.card + 2 = q+1 by omega] at hu
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by norm_num) (mul_nonneg nonneg nonneg))
    exact (mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha)).trans_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hb := ha.trans (term hl)
    have hc := hu.trans (mul_le_mul_of_nonneg_left
      (term (show q - S.card + 2 ≤ q by omega)) (by norm_num))
    exact (mul_le_mul hb hc (norm_nonneg _) nonneg).trans_eq (by ring)

/-- Cartesian source estimate for orders at least two. The order-one
case uses `first_source_bound` with the full Hessian array. -/
theorem source_bound (_hq : 2 ≤ q) (σ : Fin q → Fin 3) :
    ‖J (A d Y t) 0 (word σ (u d Y t)) z‖ ≤
      ‖iteratedFDeriv ℝ q (forcing d Y t) z‖ +
      3 * 2^q * (‖(fderiv ℝ (A d Y t) z : Chart.Lin SpatialVector (Mat 3))‖ *
        ‖iteratedFDeriv ℝ (q+1) (u d Y t) z‖ + jet q (A d Y t) z * jet q (u d Y t) z) := by
  let I := (Finset.univ : Finset (Fin q))
  have hcard : ((I.powerset.erase ∅).card : ℝ) ≤ 2^q := by
    have hc := Finset.card_le_card (Finset.erase_subset (∅ : Finset (Fin q)) I.powerset)
    rw [Finset.card_powerset,show I.card = q by simp [I]] at hc
    exact_mod_cast hc
  rw [word_equation h ht hz]
  refine (norm_sub_le ..).trans (add_le_add
    (word_bound isOpen_ball (forcing_smooth h ht) hz σ)
    ((norm_sum_le ..).trans ((Finset.sum_le_sum (subset_source h ht hz σ)).trans ?_)))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_comm (3:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by norm_num))
    (add_nonneg (by positivity) (mul_nonneg nonneg nonneg))

end Curvature.Exterior.GraphJets
