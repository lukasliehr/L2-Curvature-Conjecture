import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Lᵖ estimates for sums of lengths

Part 8, Lemma 53.2 (`st:xb-067:length-triangle`). All endpoint formulas
use the extended seminorm before converting finite values to reals.
The countable version applies to the exterior ball extension.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Curvature

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- No separate sign assumptions on the two summands are needed. -/
theorem length_triangle (hp : 1 ≤ p) {u v w : X → ℝ}
    (hu : Measurable u) (hu₀ : 0 ≤ u) (hv : MemLp v p μ) (hw : MemLp w p μ)
    (h : u ≤ᵐ[μ] v + w) :
    MemLp u p μ ∧ eLpNorm u p μ ≤ eLpNorm v p μ + eLpNorm w p μ ∧
      (eLpNorm u p μ).toReal ≤ (eLpNorm v p μ).toReal + (eLpNorm w p μ).toReal := by
  have he : eLpNorm u p μ ≤ eLpNorm v p μ + eLpNorm w p μ := by
    refine le_trans (eLpNorm_mono_ae_real ?_) (eLpNorm_add_le hv.1 hw.1 hp)
    filter_upwards [h] with x hx
    rwa [Real.norm_of_nonneg (hu₀ x)]
  have ht := ENNReal.add_lt_top.mpr ⟨hv.2, hw.2⟩
  refine ⟨⟨hu.aestronglyMeasurable, he.trans_lt ht⟩, he, ?_⟩
  rw [← ENNReal.toReal_add hv.2.ne hw.2.ne]
  exact ENNReal.toReal_mono ht.ne he

theorem length_norm_formula (μ : Measure X) (p : ℝ≥0∞) (hp : 1 ≤ p) (u : X → ℝ) :
    (p < ⊤ → eLpNorm u p μ = (∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ∧
    eLpNorm u ⊤ μ = essSup (fun x ↦ ‖u x‖ₑ) μ :=
  ⟨fun h ↦ eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' h.ne, rfl⟩

/-- Finite partial sums control the pointwise sum even when the bound
on the right is infinite. -/
theorem eLpNorm_tsum_le_tsum (hp : 1 ≤ p) {f : ℕ → X → E}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hs : ∀ᵐ x ∂μ, Summable (fun k ↦ f k x)) :
    eLpNorm (fun x ↦ ∑' k, f k x) p μ ≤ ∑' k, eLpNorm (f k) p μ := by
  refine Lp.eLpNorm_le_of_ae_tendsto (u := atTop (α := Finset ℕ))
    (f := fun s ↦ ∑ k ∈ s, f k) (.of_forall fun s ↦ ?_)
    (fun s ↦ Finset.aestronglyMeasurable_sum s (fun i _ ↦ hf i)) ?_
  · exact (eLpNorm_sum_le (fun i _ ↦ hf i) hp).trans (ENNReal.sum_le_tsum s)
  · filter_upwards [hs] with x hx
    simp only [Finset.sum_apply]
    exact hx.hasSum

end Curvature
