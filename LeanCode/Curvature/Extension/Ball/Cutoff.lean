import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth transition in the reflection parameter

Definition 24.4 (`st:extension:cutoff`). Positive-order derivatives
vanish off the closed transition interval. The constants controlling
them depend only on the derivative order and the chosen width.
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball

def cutoff (δ s : ℝ) : ℝ := Real.smoothTransition (2 * (s + δ) / δ)

theorem cutoff_smooth (δ : ℝ) : ContDiff ℝ ∞ (cutoff δ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const _)

theorem cutoff_mem (δ s : ℝ) : cutoff δ s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable {δ s : ℝ}

theorem cutoff_zero (hd : 0 < δ) (hs : s ≤ -δ) : cutoff δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

theorem cutoff_one (hd : 0 < δ) (hs : -δ / 2 ≤ s) : cutoff δ s = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

theorem cutoff_derivative_zero (hd : 0 < δ) {m : ℕ} (hm : 0 < m)
    (hs : s ∉ Icc (-δ) (-δ / 2)) : iteratedDeriv m (cutoff δ) s = 0 := by
  rcases not_and_or.mp hs with h | h
  · have he : cutoff δ =ᶠ[𝓝 s] fun _ => 0 :=
      (gt_mem_nhds (not_le.mp h)).mono fun _ ht => cutoff_zero hd ht.le
    rw [he.iteratedDeriv_eq, iteratedDeriv_const, if_neg hm.ne']
  · have he : cutoff δ =ᶠ[𝓝 s] fun _ => 1 :=
      (lt_mem_nhds (not_le.mp h)).mono fun _ ht => cutoff_one hd ht.le
    rw [he.iteratedDeriv_eq, iteratedDeriv_const, if_neg hm.ne']

theorem cutoff_derivative_bound (hd : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s, ‖iteratedDeriv m (cutoff δ) s‖ ≤ C := by
  by_cases hm : m = 0
  · refine ⟨1, le_rfl, fun s => ?_⟩
    rw [hm, iteratedDeriv_zero, Real.norm_of_nonneg (cutoff_mem δ s).1]
    exact (cutoff_mem δ s).2
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := -δ) (b := -δ / 2)).exists_bound_of_continuousOn
    ((cutoff_smooth δ).continuous_iteratedDeriv m (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)).continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (-δ) (-δ / 2)
  · exact (hc s hs).trans (le_max_right _ _)
  · rw [cutoff_derivative_zero hd (Nat.pos_of_ne_zero hm) hs, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

end Curvature.Extension.Ball
