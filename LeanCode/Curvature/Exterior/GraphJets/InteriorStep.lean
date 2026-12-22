import Curvature.Exterior.GraphJets.Levels
import Curvature.Exterior.Interior

/-!
# One elliptic step on the sequence of graph balls

For `st:fd094-1:graph-jets`, the equation for every differentiated
word has the same principal matrix and zero drift. The two thresholds
in the graph definition allow both choices of exponent. The constant
is fixed before the graph and the differentiated scalar.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior.GraphJets

open Interior (Space O μ J)
open Extension.Ball.Density (D₂)
open Extension.Classical (holderNorm)
open Einstein (Mat)

variable {r s p K D b : ℝ} {a : Space → Mat 3} {v : Space → ℝ}

theorem apply_interior (n : ℕ) (hp : p = 6 ∨ p = 12) (K D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {b : ℝ}, 0 ≤ b →
      ∀ {a : Space → Mat 3} {v : Space → ℝ},
      (∀ z ∈ O (radius n), ‖a z - 1‖ ≤ graphThreshold) →
      ContDiffOn ℝ ∞ v (O (radius n)) →
      (∀ z ∈ O (radius n), ‖v z‖ ≤ K * b) →
      MemLp (J a 0 v) (ENNReal.ofReal p) (μ (radius n)) →
      (eLpNorm (J a 0 v) (ENNReal.ofReal p) (μ (radius n))).toReal ≤ D*b →
      eLpNorm (D₂ v) (ENNReal.ofReal p) (μ (radius (n+1))) ≤ ENNReal.ofReal (B*b) ∧
      holderNorm (O (radius (n+1))) 1 (1-3/p) v ≤ ENNReal.ofReal (B*b) := by
  obtain ⟨C,hC,H⟩ := Interior.estimate (radius_pos (n+1)) (radius_succ_lt n) hp (le_refl 0)
  refine ⟨max 1 (C*(D + 8*K)),le_max_left _ _,?_⟩
  intro b hb a v ha hv hu hm hj
  have he : graphThreshold ≤ Elliptic.CZ.Localization.ε p (1/2) 2 := by
    rcases hp with rfl|rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨h₀,h₁⟩ := bounded ⟨radius_pos n,radius_le_one n⟩ hp hv.continuousOn hu
  have hw : Interior.W (radius n) p a 0 v ≤ (D + 8*K)*b := by
    rw [add_mul,mul_assoc (8:ℝ)]
    exact add_le_add hj h₁
  have hh := H a 0 v hv (fun z hz => (ha z hz).trans he) (by simp) h₀ hm
  have hl : C * Interior.W (radius n) p a 0 v ≤ max 1 (C*(D + 8*K))*b := by
    refine (mul_le_mul_of_nonneg_left hw hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hb
  have hr := hh.trans (ENNReal.ofReal_le_ofReal hl)
  exact ⟨le_self_add.trans (le_self_add.trans hr),le_add_self.trans hr⟩

theorem holder_restrict {α : ℝ} (h : r ≤ s) (v : Space → ℝ) (q : ℕ) :
    holderNorm (O r) q α v ≤ holderNorm (O s) q α v := by
  have hi : O r ⊆ O s := ball_subset_ball h
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
  · exact iSup₂_le fun x hx => le_iSup₂_of_le x (hi hx) le_rfl
  · exact iSup₂_le fun x hx => iSup₂_le fun y hy =>
      le_iSup₂_of_le x (hi hx) (le_iSup₂_of_le y (hi hy) le_rfl)

end Curvature.Exterior.GraphJets
