import Curvature.Einstein.EndWaves.Flux.Estimate

/-!
# Graph bounds for the full spatial state jet

Part 1, `st:fe001-1:waves`, Step 4. The height is C¹ and the integral
uses Lebesgue measure in the base variable. The slope and graph bound
are fixed before choosing the wave, hence also before the radius of
its initial truncation.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves

open Iteration (Domain jets Uniform size)
open Reduction (State E)
open Weighted (JetIndex)

namespace Flux

def slope := (1/8/2 : ℝ) / slopeBound

theorem slope_positive : 0 < slope := div_pos (by norm_num) slope_pos

def cost (a M c : ℝ) : ℝ :=
  (2/(1/8)) * (operator 0 * M^2 +
    error M c * ∫ _t in Icc (-a) a, M^2)

variable {a M : ℝ} {p : ℕ} {G : Iteration.Field E} {U : Iteration.Field State}
    {C : Weighted.Index → ℝ} {f : Domain → ℝ}

theorem Data.graph (h : Data a M p G U) (hc : Forces p M C)
    (hf : ContDiff ℝ 1 f) (ht : ∀ x, f x ∈ Icc (-a/2) (a/2))
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ slope) :
    let F := fun x => Z p (U (f x)) x
    MemLp F 2 volume ∧ lpNorm F 2 volume ^ 2 ≤ ∑ α : JetIndex p, cost a M (C α.val) := by
  intro F
  have H (α : JetIndex p) : MemLp (fun x => F x α) 2 volume ∧
      lpNorm (fun x => F x α) 2 volume ^ 2 ≤ cost a M (C α.val) :=
    (h.estimate hc α).flux_estimate hf ht hd (div_mul_cancel₀ _ slope_pos.ne').le
  have hm : MemLp F 2 volume := memLp_piLp_iff.mpr fun α => (H α).1
  refine ⟨hm, ?_⟩
  rw [tuple_norm_sq hm]
  exact Finset.sum_le_sum fun α _ => (H α).2

end Flux

/-- All indices, including the zero index, with the same slope and
bound for all data. The last inequality uses the extended integral. -/
theorem graph_bound {a M : ℝ} {p : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (hM : 1 ≤ M) :
    ∃ d B : ℝ, 0 < d ∧ 1 ≤ B ∧
    ∀ {T R : ℝ} {C : ℕ → ℕ → ℝ} {G₀ v₀ : Domain → E}
      {G : Iteration.Field E} {U : Iteration.Field State},
      Uniform 4 T R C G₀ v₀ G U → 2*a < T/2 →
      (∀ t ∈ Icc (-(2*a)) (2*a), size p (U t) ≤ M) →
      ∀ f : Domain → ℝ, ContDiff ℝ 1 f → (∀ x, f x ∈ Icc (-a/2) (a/2)) →
      (∀ x, ‖fderiv ℝ f x‖ ≤ d) →
      let F := fun x => Z p (U (f x)) x
      MemLp F 2 volume ∧ lpNorm F 2 volume ^ 2 ≤ B ∧
        (∫⁻ x, ‖F x‖ₑ ^ 2) ≤ ENNReal.ofReal B := by
  obtain ⟨K,hK⟩ := Flux.forces hp hM
  let L := ∑ α : JetIndex p, Flux.cost a M (K α.val)
  refine ⟨Flux.slope, max 1 L, Flux.slope_positive, le_max_left _ _, ?_⟩
  intro T R C G₀ v₀ G U h hat hb f hf ht hd F
  obtain ⟨hm,he⟩ := (Flux.data h ha hat hp hM hb).graph hK hf ht hd
  have hB : lpNorm F 2 volume ^ 2 ≤ max 1 L := he.trans (le_max_right _ _)
  refine ⟨hm,hB,?_⟩
  have hi : eLpNorm F 2 volume ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := volume) (p := 2) two_ne_zero
  rw [← hi, ← ofReal_lpNorm hm, ← ENNReal.ofReal_pow lpNorm_nonneg]
  exact ENNReal.ofReal_le_ofReal hB

end Curvature.Einstein.EndWaves
