import Curvature.Einstein.State.MixedBounds.Estimate
import Curvature.Einstein.State.TimeJets

/-!
# Mixed derivative estimates for a smooth nonlinear solution

Lemma 27.49 (`st:a15-wave:iteration`). Choose the constants before
the interval and the solution. Time derivatives are the actual
within-derivatives of the curve and the spatial norm counts each
multi-index once. The estimate does not divide by a state norm.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Reduction (E State)
open Sobolev (MultiIndex indices)

theorem mixed_bounds (L : Region) {H : ℝ} (hH : 1 ≤ H) (j m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Region} {T : ℝ} {G : Field E} {U : Field State},
      SmoothPath K L T G U → Solves T G U U → ∀ t ∈ Icc (-T) T, size 2 (U t) ≤ H →
        size m (timeJet T j U t) ≤ C * size (max 2 (m+j)) (U t) := by
  let r := max 2 (m+j)
  have hc (α : MultiIndex 3) (ha : α ∈ indices 3 m) :=
    MixedBounds.component L hH (show 2 ≤ r from le_max_left _ _) j α
      ((Nat.add_le_add_right (Weighted.mem_indices.mp ha) j).trans (le_max_right _ _))
  choose! C hC he using hc
  let B := Real.sqrt (∑ α ∈ indices 3 m, C α ^ 2)
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro K T G U h hs t ht hl
  have hn : 0 ≤ size r (U t) := ENNReal.toReal_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [(h.smooth.timeJet_curve h.time j).size_sq_classical m ht,
    mul_pow,show B^2 = ∑ α ∈ indices 3 m, C α ^ 2 from
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul]
  refine Finset.sum_le_sum fun α ha => ?_
  have hα := he α ha h hs t ht hl
  rw [← funext (h.smooth.jets_timeJet h.time j α ht)] at hα
  rw [← mul_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (hC α ha) hn) hα) _

end Curvature.Einstein.Iteration
