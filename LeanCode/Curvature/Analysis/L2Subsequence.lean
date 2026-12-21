import Curvature.Heat.MeasureLimits
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Subsequences under real L² convergence

Part 3, `st:xb-012:L2-subsequence`. Translate the square-root norm
into the real norm of the original representatives, then use convergence
in measure. There is no finiteness assumption on the measure space.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Curvature

theorem l2_subsequence {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (hi : ∀ n, Integrable (fun x => |f n x| ^ 2) μ) (hj : Integrable (fun x => |g x| ^ 2) μ)
    (ht : Tendsto (fun n => √(∫ x, |f n x - g x| ^ 2 ∂μ)) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g ∧
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, Tendsto (fun n => f (σ n) x) atTop (𝓝 (g x)) := by
  have hf' : ∀ n, MemLp (f n) 2 μ := fun n =>
    (memLp_two_iff_integrable_sq_norm (hf n)).mpr (hi n)
  have hg' := (memLp_two_iff_integrable_sq_norm hg).mpr hj
  have hl : Tendsto (fun n => lpNorm (f n - g) 2 μ) atTop (𝓝 0) := by
    refine ht.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp) ((hf n).sub hg),
      ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, one_div]
    simp only [Pi.sub_apply, Real.rpow_two, Real.norm_eq_abs]
  have h := Heat.convergence_in_measure (by norm_num : (1:ℝ≥0∞) ≤ 2) hf' hg' hl
  exact ⟨h,h.exists_seq_tendsto_ae⟩

end Curvature
