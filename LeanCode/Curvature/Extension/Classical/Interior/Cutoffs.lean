import Curvature.Extension.Classical.Interior.Split
import Curvature.Sobolev.LocalTools

/-! # The initial cutoff and the uniform derivative constants of all later cutoffs -/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Interior

theorem initial_cutoff :
    ∃ η : X → ℝ, ContDiff ℝ ∞ η ∧ (∀ x, η x ∈ Icc (0:ℝ) 1) ∧
      tsupport η ⊆ (shellG : Set X) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ tsupport κ.toFun, ∀ y, η y ≠ 1 → c*1 ≤ ‖x-y‖ := by
  obtain ⟨η,hr,⟨U,ho,hs,_,he⟩,_⟩ := Sobolev.local_cutoff κ.compact.isCompact κ.support
  obtain ⟨c,hc,h⟩ := κ.compact.isCompact.exists_thickening_subset_open ho hs
  refine ⟨η,η.contDiff,hr,η.tsupport_subset,c,hc,fun x hx y hy => ?_⟩
  rw [mul_one]
  refine le_of_not_gt fun hh => hy (he y (h (mem_thickening_iff.mpr ⟨x,hx,?_⟩)))
  rwa [dist_comm,dist_eq_norm]

theorem initial_high_bound : ∃ D : ℝ, 0 < D ∧ ∀ l : ℕ, l ≤ 2 → ∀ x,
    ‖iteratedFDeriv ℝ l κ.toFun x‖ ≤ D * ((1:ℝ)^l)⁻¹ := by
  obtain ⟨B,hB⟩ := compact_jets κ.smooth κ.compact
  let D := 1 + ∑ l ∈ Finset.range 3, |B l|
  refine ⟨D, by unfold D; positivity, fun l hl x => ?_⟩
  rw [one_pow,inv_one,mul_one]
  exact (hB l x (mem_univ _)).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : l < 3))).trans (le_add_of_nonneg_left zero_le_one)))

theorem Shell.high_bound (H : Shell) : ∃ D : ℝ, 0 < D ∧
    ∀ t s : ℝ, 0 ≤ t → s ≤ 1 → t < s → ∀ l : ℕ, l ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ l (H.highCut t s) x‖ ≤ D * ((s-t)^l)⁻¹ := by
  choose B hB hb using H.highCut_bound
  let D := 1 + ∑ l ∈ Finset.range 3, |B l|
  refine ⟨D, by unfold D; positivity, fun t s ht hs hts l hl x => ?_⟩
  have hh : B l ≤ D := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega : l < 3))).trans (le_add_of_nonneg_left zero_le_one))
  exact (hb l t s ht hs hts x).trans
    (mul_le_mul_of_nonneg_right hh (inv_nonneg.mpr (pow_nonneg (sub_nonneg.mpr hts.le) _)))

theorem combine_split {A B b E U : ℝ} {m : ℕ}
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hb : 0 < b) (hb' : b ≤ 1) :
    U + A * (b^m)⁻¹ * E + B * (b^(m+3))⁻¹ * E ≤ U + (A+B) * (b^(m+3))⁻¹ * E := by
  have hi : (b^m)⁻¹ ≤ (b^(m+3))⁻¹ :=
    (inv_le_inv₀ (pow_pos hb _) (pow_pos hb _)).mpr
      (pow_le_pow_of_le_one hb.le hb' (by omega))
  rw [add_assoc,add_mul A B,add_mul]
  exact add_le_add_right (add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hA) hE) _) _

end Curvature.Extension.Classical.Interior
