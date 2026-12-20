import Curvature.Extension.Classical.Free.Metric
import Curvature.Extension.Classical.SeedNorm

/-!
# Uniform estimates for the free seed

Part 8, Lemma 42.4 (`st:classical-extension:free`, lines 349–406).
All constants, including the complete family of weighted estimates,
are fixed before the choice of the datum. The smallness condition
involves only the metric perturbation on the unit ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

theorem seed_bound (c : Choices) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Data, d.seedNorm c ≤ ENNReal.ofReal C * d.δ := by
  obtain ⟨Cg, hg, hg'⟩ := weighted_extend c 2 (-1/2)
  obtain ⟨Ck, hk, hk'⟩ := weighted_extend c 1 (-3/2)
  let a := Real.sqrt (Nat.factorial 2) * Cg
  let b := Real.sqrt (Nat.factorial 1) * Ck
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hg
  refine ⟨max a b, ha.trans_le (le_max_left _ _), fun d => ?_⟩
  apply (pNorm_le (d.qFree c) (d.kFree c)).trans
  rw [Data.δ, Data.D, mul_add]
  apply add_le_add
  · apply (ordered_comparison _ _ _ _).2.trans
    apply (mul_le_mul_right (hg' _ d.perturbation_data) _).trans
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left a b)) _
  · apply (ordered_comparison _ _ _ _).2.trans
    apply (mul_le_mul_right (hk' _ d.k_data) _).trans
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right a b)) _

/-- Conclusions for a single admissible datum, keeping the simultaneous
bounds in all orders and weights. The symmetry of both fields is enforced
by the codomain. -/
structure FreeBounds (c : Choices) (d : Data) (CP : ℝ) (C : ℕ → ℝ → ℝ) : Prop where
  q_eq : d.qFree c = fun x => d.gFree c x - eSym
  q_smooth : ContDiff ℝ (∞ : ℕ∞ω) (d.qFree c)
  k_smooth : ContDiff ℝ (∞ : ℕ∞ω) (d.kFree c)
  q_compact : HasCompactSupport (d.qFree c)
  k_compact : HasCompactSupport (d.kFree c)
  q_support : tsupport (d.qFree c) ⊆ closedBall 0 (1 + c.width)
  k_support : tsupport (d.kFree c) ⊆ closedBall 0 (1 + c.width)
  narrow : closedBall 0 (1 + c.width) ⊆ (B (5/4) : Set X)
  agrees : ∀ x ∈ closedBall (0 : X) 1, d.gFree c x = d.g x ∧ d.kFree c x = d.k x
  elliptic : Elliptic (d.gFree c)
  weighted : ∀ m ν,
    multiNorm ⊤ m ν (d.qFree c) ≤ ENNReal.ofReal (C m ν) * unweightedNorm (B 1) m d.perturbation ∧
    multiNorm ⊤ m ν (d.kFree c) ≤ ENNReal.ofReal (C m ν) * unweightedNorm (B 1) m d.k
  seed : d.seedNorm c ≤ ENNReal.ofReal CP * d.δ

theorem free (c : Choices) :
    ∃ (ε CP : ℝ) (C : ℕ → ℝ → ℝ), 0 < ε ∧ ε ≤ 1 ∧ 0 < CP ∧ (∀ m ν, 0 < C m ν) ∧
      ∀ d : Data, unweightedNorm (B 1) 2 d.perturbation ≤ ENNReal.ofReal ε →
        FreeBounds c d CP C := by
  obtain ⟨ε, hε, hε', he⟩ := free_threshold c
  obtain ⟨CP, hP, hP'⟩ := seed_bound c
  choose C hC hC' using weighted_extend c
  refine ⟨ε, CP, C, hε, hε', hP, hC, fun d hd => ?_⟩
  exact {
    q_eq := funext fun x => by simp [Data.gFree]
    q_smooth := d.qFree_smooth c
    k_smooth := d.kFree_smooth c
    q_compact := Ball.compact_extend c.width_range.1 d.perturbation
    k_compact := Ball.compact_extend c.width_range.1 d.k
    q_support := d.qFree_support c
    k_support := d.kFree_support c
    narrow := support_narrow c
    agrees := fun _ hx => d.free_agrees c hx
    elliptic := elliptic_of_small (he d hd)
    weighted := fun m ν => ⟨hC' m ν _ d.perturbation_data, hC' m ν _ d.k_data⟩
    seed := hP' d }

end Curvature.Extension.Classical
