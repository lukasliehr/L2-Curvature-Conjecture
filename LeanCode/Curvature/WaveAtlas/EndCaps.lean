import Curvature.WaveAtlas.EndCaps.Basic

/-!
# Compact exhaustion by the fixed caps

Lemma `st:fb203-1:end-caps`. A connected tail that misses the
frontier of a relatively compact neighborhood of the original
core cannot lie inside that neighborhood. This yields compact
containment without assuming a complete auxiliary metric. It
also gives closedness of each tail past the original radius.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas.Layout

open Harmonic (X)
open Green (endCap endTail closedTail)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [T2Space Y] [NoncompactSpace Y]
    {r R s H : ℝ} {N : ℕ} (L : Layout Y r R N)

theorem compact_inside {Q : Set Y} (hQ : IsCompact Q) :
    ∃ H, R+3*r ≤ H ∧ Q ⊆ interior (endCap L.Φ H) := by
  letI : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace X Y
  obtain ⟨U,ho,hs,hc⟩ := exists_isOpen_superset_and_isCompact_closure (hQ.union L.compact)
  have he : closure U ∩ Uᶜ ⊆ L.Φ.source := by
    rw [L.end_source]
    exact fun _ hx hk => hx.2 (hs (.inr hk))
  have hk := hc.inter_right ho.isClosed_compl
  obtain ⟨b,hb⟩ := hk.bddAbove_image (L.Φ.continuousOn.mono he).norm
  let H := max b (R+3*r)
  have ht : endTail L.Φ H ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases h : x ∈ U
    · exact .inl h
    exact .inr fun hc => (not_le_of_gt (show H < ‖L.Φ x‖ from hx.2))
      ((hb ⟨x,⟨hc,h⟩,rfl⟩).trans (le_max_left ..))
  have hR : R < H := lt_of_lt_of_le (by linarith [L.r_mem.1] : R < R+3*r) (le_max_right ..)
  have hd : Disjoint U (closure U)ᶜ := disjoint_compl_right.mono_left subset_closure
  rcases (L.tail_connected hR).isPreconnected.subset_or_subset ho isClosed_closure.isOpen_compl
      hd ht with hu|hu
  · have hh : endCap L.Φ H ∪ closure U = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases h : x ∈ endTail L.Φ H
      · exact .inr (subset_closure (hu h))
      exact .inl h
    exact ((L.compact_cap H).union hc).ne_univ hh |>.elim
  · refine ⟨H,le_max_right ..,(show Q ⊆ U from fun _ hx => hs (.inl hx)).trans
      (interior_maximal ?_ ho)⟩
    exact fun _ hx hy => hu hy (subset_closure hx)

theorem tail_closed (hs : R < s) : IsClosed (closedTail L.Φ s) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨H,_,hH⟩ := L.compact_inside (isCompact_singleton (x := p))
  let C := L.Φ.symm '' annulus s H
  have hc : IsClosed C := (L.compact_annulus hs H).isClosed
  have he : p ∉ C := by
    rintro ⟨x,hx,rfl⟩
    have ht : x ∈ L.Φ.target := L.end_target.symm.le (hs.trans_le hx.1)
    exact hp ⟨L.Φ.map_target ht,by rw [L.Φ.right_inv ht]; exact hx.1⟩
  refine mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.mp (hH (mem_singleton p)))
    (hc.isOpen_compl.mem_nhds he)) ?_
  intro x hx hx'
  exact hx.2 ⟨L.Φ x,⟨hx'.2,(Green.cap_mem hx'.1).mp hx.1⟩,L.Φ.left_inv hx'.1⟩

theorem cap_interior (hs : R < s) (h : H < s) :
    endCap L.Φ H ⊆ interior (endCap L.Φ s) := by
  have hh : (closedTail L.Φ s)ᶜ ⊆ endCap L.Φ s :=
    fun _ hx hy => hx ⟨hy.1,le_of_lt hy.2⟩
  exact fun _ hx => interior_maximal hh (L.tail_closed hs).isOpen_compl
    (fun hy => hx ⟨hy.1,h.trans_le hy.2⟩)

def radius (n : ℕ) (r R : ℝ) := R + 3*r + n

include L in
omit [T2Space Y] [NoncompactSpace Y] in
theorem radius_large (n : ℕ) : R < radius n r R := by
  unfold radius
  linarith [L.r_mem.1]

def exhaustion : CompactExhaustion Y where
  toFun n := endCap L.Φ (radius n r R)
  isCompact' _ := L.compact_cap _
  subset_interior_succ' n := L.cap_interior (L.radius_large _) (by unfold radius; push_cast; linarith)
  iUnion_eq' := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨H,_,hH⟩ := L.compact_inside (isCompact_singleton (x := x))
    obtain ⟨n,hn⟩ := exists_nat_gt H
    exact ⟨n,L.cap_mono (by unfold radius; linarith [L.R_ge,L.r_mem.1])
      (interior_subset (hH (mem_singleton x)))⟩

theorem exhaustion_connected (n : ℕ) : IsConnected (L.exhaustion n)ᶜ := by
  change IsConnected (endTail L.Φ (radius n r R))ᶜᶜ
  rw [compl_compl]
  exact L.tail_connected (L.radius_large n)

theorem end_caps :
    (∀ H ≥ R+3*r, IsCompact (endCap L.Φ H) ∧ IsConnected (endTail L.Φ H)) ∧
    (∀ Q : Set Y, IsCompact Q → ∃ H, R+3*r ≤ H ∧ Q ⊆ interior (endCap L.Φ H)) ∧
    (∀ s, R < s → IsClosed (closedTail L.Φ s)) ∧
    (∀ n, IsConnected (L.exhaustion n)ᶜ) :=
  ⟨fun _ h => ⟨L.compact_cap _,L.tail_connected (by linarith [L.r_mem.1])⟩,
    fun _ h => L.compact_inside h,fun _ => L.tail_closed,L.exhaustion_connected⟩

end Curvature.WaveAtlas.Layout
