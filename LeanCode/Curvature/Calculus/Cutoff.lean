import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A smooth compact cutoff inside an open set

Part 2, Lemma 7.8 (`st:fm007-1:cutoff`). Thickening the compact set
before choosing the positive functions ensures that even the closure
of the nonzero set stays inside the open set. The construction permits
an empty compact set and a zero-dimensional ambient space.
-/

open Set Metric
open scoped ContDiff

namespace Curvature

theorem smooth_compact_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (h : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      EqOn χ 1 K ∧ tsupport χ ⊆ U := by
  obtain ⟨δ, hδ, hd⟩ := hK.exists_cthickening_subset_open hU h
  let C := cthickening δ K
  have hc : IsCompact C := hK.cthickening
  have hk : K ⊆ interior C := fun x hx ↦ mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds x hδ) (closedBall_subset_cthickening hx δ))
  obtain ⟨f, hf, hfs, hfr⟩ := (isOpen_interior (s := C)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g, hg, hgs, hgr⟩ := hK.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hf₀ (x) := (hfr (mem_range_self x)).1
  have hg₀ (x) := (hgr (mem_range_self x)).1
  have hpos (x) : 0 < f x + g x := by
    by_cases hx : x ∈ K
    · have hfx : f x ≠ 0 := show x ∈ Function.support f from hf.symm ▸ hk hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hf₀ x) hfx.symm) (hg₀ x)
    · have hgx : g x ≠ 0 := show x ∈ Function.support g from hg.symm ▸ hx
      exact add_pos_of_nonneg_of_pos (hf₀ x) (lt_of_le_of_ne (hg₀ x) hgx.symm)
  let χ := fun x ↦ f x / (f x + g x)
  have hs : tsupport χ ⊆ C := by
    refine closure_minimal ?_ hc.isClosed
    intro x hx
    apply interior_subset
    rw [← hf]
    exact fun hz ↦ hx (by simp [χ, hz])
  refine ⟨χ, hfs.div (hfs.add hgs) (fun x ↦ (hpos x).ne'),
    hc.of_isClosed_subset (isClosed_tsupport _) hs, fun x ↦ ?_, ?_, hs.trans hd⟩
  · exact ⟨div_nonneg (hf₀ x) (hpos x).le,
      (div_le_one (hpos x)).mpr (le_add_of_nonneg_right (hg₀ x))⟩
  · intro x hx
    have hgx : g x = 0 := Function.notMem_support.mp (by rw [hg]; exact notMem_compl_iff.mpr hx)
    have hfx : f x ≠ 0 := show x ∈ Function.support f from hf.symm ▸ hk hx
    simp [χ, hgx, hfx]

end Curvature
