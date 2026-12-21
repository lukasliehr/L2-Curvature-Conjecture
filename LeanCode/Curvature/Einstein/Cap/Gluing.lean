import Curvature.Einstein.Cap.Gluing.Agreement
import Curvature.Einstein.Cap.Gluing.Selection
import Curvature.Einstein.Cap.Gluing.Local

/-!
# A single matching isometry near a compact cap

Step 3 of `st:einstein-b:cap-matching:same-side`. Select a map with
the given germ at each point of the compact set. On the open set where
it agrees locally with one of the isometries, it is locally invertible.
The compact inverse lemma then gives one open source, with one inverse
on its open image. The nonempty compact case supplies the ambient
points needed for total representatives of partial maps.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold S ∞ N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M] [T2Space M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] [T2Space P] {ε : ℝ}
    {A : Face N M ε} {B : Face N P ε} {K : Set N}

theorem glue (hl : ∀ p : N, ∃ e : OpenPartialHomeomorph M P,
    A.j p ∈ e.source ∧ LocalMatch A B e) (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ e : OpenPartialHomeomorph M P, A.j '' K ⊆ e.source ∧ LocalMatch A B e := by
  letI : LocallyCompactSpace Half := (R).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Half M
  have hk := hc.image A.smooth.continuous
  letI : Nonempty M := (hn.image A.j).to_type
  choose e hp he using hl
  obtain ⟨f,hf⟩ := select_germs A.j hk hn (fun i => (e i).source)
    (fun i => (e i).open_source) hp (fun i => ⇑(e i))
    (fun i _ j hj => (he j).agree (he i) hj (hp i))
  let O := {x : M | ∃ i, x ∈ (e i).source ∧ f =ᶠ[𝓝 x] e i}
  have ho : IsOpen O := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨i,hi,heq⟩
    filter_upwards [(e i).open_source.mem_nhds hi,eventually_eventually_nhds.mpr heq]
      with y hy hy'
    exact ⟨i,hy,hy'⟩
  have hs : A.j '' K ⊆ O := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨i,hp i,hf i hi⟩
  have hlabel (i) (hi : i ∈ K) : f (A.j i) = B.j i :=
    (hf i hi).eq_of_nhds.trans ((he i).labels i (hp i))
  have hi : InjOn f (A.j '' K) := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hij
    rw [hlabel i hi,hlabel j hj] at hij
    exact congrArg A.j (B.embedding.injective hij)
  have hd : ∀ p ∈ A.j '' K, IsLocalDiffeomorphAt R R ∞ f p := by
    rintro _ ⟨i,hi,rfl⟩
    exact (he i).local_diffeomorph (hp i) (hf i hi)
  obtain ⟨φ,hφ,h₁,h₂,_,_⟩ := Registration.compact_partial ho hk hs hi hd
  refine ⟨φ,h₁,LocalMatch.of_local ?_⟩
  intro p h
  obtain ⟨i,hi,hg⟩ := h₂ h
  exact ⟨e i,hi,he i,hφ.symm ▸ hg⟩

end Curvature.Einstein.Cap
