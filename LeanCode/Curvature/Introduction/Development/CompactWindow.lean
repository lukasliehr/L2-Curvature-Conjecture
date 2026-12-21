import Curvature.Geometry.Time.Basic
import Mathlib.Topology.Order.Compact

/-!
# Compact intervals inside chart windows

Lemma `st:fd208-1:compact-window`. Use the order topology of the
clock subtype so the interval can meet either attained endpoint.
-/

open Filter Set
open scoped Topology

namespace Curvature.Time.Forward

theorem compact_window {J : Forward} {s : J} {U : Set J} (ho : IsOpen U) (hs : s ∈ U) :
    ∃ B : Set J, B ⊆ U ∧ B.OrdConnected ∧ IsCompact B ∧ B ∈ 𝓝 s := by
  letI : OrdConnected J.carrier := J.connected
  obtain ⟨a, b, _, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds hs)
  refine ⟨Icc a b, hsub, ordConnected_Icc, ?_, hn⟩
  have he : Subtype.val '' Icc a b = Icc a.val b.val := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, hy.2⟩
    · intro hx
      exact ⟨⟨x, J.connected.out a.property b.property hx⟩, ⟨hx.1, hx.2⟩, rfl⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, he]
  exact isCompact_Icc

end Curvature.Time.Forward
