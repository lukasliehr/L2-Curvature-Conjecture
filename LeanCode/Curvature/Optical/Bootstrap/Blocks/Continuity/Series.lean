import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Continuous paths in the sum of the block norms

In `st:fd112-2:blocks`, the summable bound is the sequence of
literal suprema. Apply uniform convergence to the individual
coordinates inserted in the Banach space of summable lists.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Massive.MovingForm

variable {I E : Type*} [NormedAddCommGroup E] {u : ℕ → I → E}
    {b : ℕ → ℝ≥0∞} (hb : (∑' j, b j) ≠ ⊤) (hu : ∀ j t, ‖u j t‖ₑ ≤ b j)

include hb hu in
theorem series_bound (j : ℕ) (t : I) : ‖u j t‖ ≤ (b j).toReal := by
  rw [← toReal_enorm]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hb (ENNReal.le_tsum (f := b) j)) (hu j t)

include hb hu in
theorem series_mem (t : I) : Memℓp (fun j => u j t) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_one,Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => series_bound hb hu j t) (ENNReal.summable_toReal hb)

include hb hu in
theorem series_continuous [TopologicalSpace I] [CompleteSpace E] (hc : ∀ j, Continuous (u j)) :
    Continuous (fun t => (⟨fun j => u j t,series_mem hb hu t⟩ : lp (fun _ : ℕ => E) 1)) := by
  let f (j : ℕ) (t : I) := lp.single (E := fun _ : ℕ => E) 1 j (u j t)
  have he (t : I) : (⟨fun j => u j t,series_mem hb hu t⟩ : lp (fun _ : ℕ => E) 1) =
      ∑' j, f j t :=
    (lp.hasSum_single ENNReal.one_ne_top (⟨fun j => u j t,series_mem hb hu t⟩ :
      lp (fun _ : ℕ => E) 1)).tsum_eq.symm
  simp_rw [he]
  refine continuous_tsum (f := f) (fun j =>
    (lp.isometry_single (E := fun _ : ℕ => E) (p := 1) j).continuous.comp (hc j))
    (ENNReal.summable_toReal hb) fun j t => ?_
  dsimp only [f]
  rw [lp.norm_single zero_lt_one]
  exact series_bound hb hu j t

theorem series_norm (v : lp (fun _ : ℕ => E) 1) : ‖v‖ = ∑' j, ‖v j‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp

end Curvature.Optical.Massive.MovingForm
