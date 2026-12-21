import Mathlib.Topology.Separation.Hausdorff

/-!
# Injectivity on an open neighbourhood of a compact set

`st:einstein-b:cap-matching:injectivity`. The neighbourhood theorem in
mathlib uses the product neighbourhood of the compact set with itself.
There is no separation requirement on the source space.
-/

open Filter Set
open scoped Topology

namespace Curvature.Einstein

theorem cap_injectivity {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {L : Set X} {f : X → Y} (hL : IsCompact L) (hf : Continuous f) (hi : InjOn f L)
    (hl : ∀ p ∈ L, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ InjOn f U) :
    ∃ W : Set X, IsOpen W ∧ L ⊆ W ∧ InjOn f W := by
  refine hi.exists_isOpen_superset hL (fun _ _ => hf.continuousAt) ?_
  intro p hp
  obtain ⟨U,ho,hp',hu⟩ := hl p hp
  exact ⟨U,ho.mem_nhds hp',hu⟩

end Curvature.Einstein
