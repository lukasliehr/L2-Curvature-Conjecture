import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Propagation of a finite observer bound

The time variable lives on the actual closed cut. The extension hypothesis only
needs a neighbourhood to the right of each positive interior point. In particular
there is no common restart width and no finiteness hypothesis at the final cap.
-/

open Filter Set Topology
open scoped ENNReal

namespace Curvature

variable {b : ℝ}

/-- Supremum on a closed window of the time domain, with value zero on an empty window. -/
noncomputable def windowSup (h : Icc (0 : ℝ) b → ℝ≥0∞) (s t : ℝ) : ℝ≥0∞ :=
  ⨆ u : Icc (0 : ℝ) b, ⨆ (_ : u.val ∈ Icc s t), h u

theorem windowSup_le_iff {h : Icc (0 : ℝ) b → ℝ≥0∞} {s t : ℝ} {D : ℝ≥0∞} :
    windowSup h s t ≤ D ↔ ∀ u, u.val ∈ Icc s t → h u ≤ D := by
  simp only [windowSup, iSup_le_iff]

/-- Sequential lower semicontinuity on a closed time cut gives closed sublevels
in the real line. The proof keeps the domain witness attached to each time. -/
theorem isClosed_timeSublevel (h : Icc (0 : ℝ) b → ℝ≥0∞) (D : ℝ≥0∞)
    (hlsc : ∀ (v : ℕ → Icc (0 : ℝ) b) (u), Tendsto v atTop (𝓝 u) →
      h u ≤ liminf (h ∘ v) atTop) :
    IsClosed {t : ℝ | ∃ ht : t ∈ Icc (0 : ℝ) b, h ⟨t, ht⟩ ≤ D} := by
  apply isSeqClosed_iff_isClosed.mp
  intro x t hx hxt
  choose hxI hxD using hx
  have ht := isClosed_Icc.mem_of_tendsto hxt (Eventually.of_forall hxI)
  let v : ℕ → Icc (0 : ℝ) b := fun i => ⟨x i, hxI i⟩
  have hv : Tendsto v atTop (𝓝 ⟨t, ht⟩) := tendsto_subtype_rng.mpr hxt
  exact ⟨ht, (hlsc v _ hv).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hxD).frequently)⟩

/-- Lemma 1.28, `st:fe001-1:first-loss`. Finite prefixes improve to a fixed
finite bound. Sequential lower semicontinuity and local finiteness from any
bounded interior time then propagate the bound through the whole closed cut. -/
theorem firstLoss (hb : 0 < b) (h : Icc (0 : ℝ) b → ℝ≥0∞) {D : ℝ≥0∞} (hD : D < ∞)
    (hstart : ∃ a ∈ Ioc (0 : ℝ) b, windowSup h 0 a < ∞)
    (himprove : ∀ a ∈ Ioc (0 : ℝ) b, windowSup h 0 a < ∞ →
      ∀ u, u.val ∈ Icc (0 : ℝ) a → h u ≤ D)
    (hlsc : ∀ (v : ℕ → Icc (0 : ℝ) b) (u), Tendsto v atTop (𝓝 u) →
      h u ≤ liminf (h ∘ v) atTop)
    (hrestart : ∀ u, 0 < u.val → u.val < b → h u ≤ D →
      ∃ r ∈ Ioc (0 : ℝ) (b - u.val), windowSup h u.val (u.val + r) < ∞) :
    (⨆ u, h u) ≤ D := by
  let S := {t : ℝ | ∃ ht : t ∈ Icc (0 : ℝ) b, h ⟨t, ht⟩ ≤ D}
  have closed : IsClosed (S ∩ Icc 0 b) := (isClosed_timeSublevel h D hlsc).inter isClosed_Icc
  have improved (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) b) (hfin : windowSup h 0 a < ∞) :
      Icc (0 : ℝ) a ⊆ S := by
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) b := ⟨hx.1, hx.2.trans ha.2⟩
    exact ⟨hx', himprove a ha hfin ⟨x, hx'⟩ hx⟩
  obtain ⟨a, ha, hfin⟩ := hstart
  have initial := improved a ha hfin
  have full : Icc (0 : ℝ) b ⊆ S := by
    apply closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (initial ⟨le_rfl, ha.1.le⟩)
    intro t ht hleft
    rcases ht.1.eq_or_lt with rfl | htpos
    · exact (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hb).mpr
        ⟨a, ha, Ioo_subset_Icc_self.trans initial⟩
    apply (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset ht.2).mpr
    obtain ⟨htI, htD⟩ := hleft (right_mem_Icc.mpr ht.1)
    obtain ⟨r, hr, hright⟩ := hrestart ⟨t, htI⟩ htpos ht.2 htD
    have htr : t + r ∈ Ioc t b := ⟨lt_add_of_pos_right _ hr.1, add_le_of_le_sub_left hr.2⟩
    have hfinite : windowSup h 0 (t + r) < ∞ := by
      refine lt_of_le_of_lt ?_ (max_lt hD hright)
      apply windowSup_le_iff.mpr
      intro u hu
      rcases le_total u.val t with hut | htu
      · obtain ⟨_, huD⟩ := hleft ⟨hu.1, hut⟩
        exact le_max_of_le_left huD
      · exact le_max_of_le_right (windowSup_le_iff.mp le_rfl u ⟨htu, hu.2⟩)
    exact ⟨t + r, htr, Ioo_subset_Icc_self.trans
      ((Icc_subset_Icc_left ht.1).trans (improved _ ⟨htpos.trans htr.1, htr.2⟩ hfinite))⟩
  exact iSup_le fun u => (full u.property).choose_spec

end Curvature
