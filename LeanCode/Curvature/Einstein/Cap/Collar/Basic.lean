import Curvature.Einstein.Cap.Match

/-!
# Smooth relative collars of a labelled face

For `st:einstein-b:cap-matching:same-side`, a collar is an open embedding
of the signed half product with representatives in both directions on
open coordinate neighbourhoods. The inverse representatives recover
the time and label. No extension of the inverse outside the image is
needed, even when the label manifold is empty.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

def window (ε b : ℝ) : Set ℝ := {s | 0 ≤ ε * s ∧ ε * s < b}

def box {N : Type*} (ε b : ℝ) (V : Set N) := window ε b ×ˢ V

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε b : ℝ}

structure Collar (A : Face N M ε) (b : ℝ) (V : Set N) (F : ℝ × N → M) : Prop where
  positive : 0 < b
  openBase : IsOpen V
  embedding : Topology.IsOpenEmbedding ((box ε b V).restrict F)
  labels : ∀ q ∈ V, F (0,q) = A.j q
  boundary : ∀ s ∈ window ε b, ∀ q ∈ V, (R).IsBoundaryPoint (F (s,q)) ↔ s = 0
  forward : ∀ χ ∈ maximalAtlas S ∞ N, ∀ s ∈ window ε b, ∀ q ∈ V, q ∈ χ.source →
    ∀ a, F (s,q) ∈ (extChartAt R a).source →
      ∃ (f : ℝ × Space → X) (U : Set (ℝ × Space)),
        IsOpen U ∧ (s,χ q) ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
        ∀ r ∈ window ε b, ∀ y ∈ V, y ∈ χ.source → (r,χ y) ∈ U →
          F (r,y) ∈ (extChartAt R a).source ∧ f (r,χ y) = extChartAt R a (F (r,y))
  inverse : ∀ χ ∈ maximalAtlas S ∞ N, ∀ s ∈ window ε b, ∀ q ∈ V, q ∈ χ.source →
    ∀ a, F (s,q) ∈ (extChartAt R a).source →
      ∃ (g : X → ℝ × Space) (U : Set X),
        IsOpen U ∧ extChartAt R a (F (s,q)) ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
        ∀ r ∈ window ε b, ∀ y ∈ V, F (r,y) ∈ (extChartAt R a).source →
          extChartAt R a (F (r,y)) ∈ U → y ∈ χ.source ∧
          g (extChartAt R a (F (r,y))) = (r,χ y)

theorem zero_mem_window (ε : ℝ) (hb : 0 < b) : 0 ∈ window ε b := by
  simp [window,hb]

namespace Collar

variable {A : Face N M ε} {V : Set N} {F : ℝ × N → M} (h : Collar A b V F)

theorem empty (A : Face N M ε) (hb : 0 < b) (F : ℝ × N → M) :
    Collar A b ∅ F where
  positive := hb
  openBase := isOpen_empty
  embedding := by
    letI : IsEmpty ↥(box ε b (∅ : Set N)) := ⟨fun z => z.2.2.elim⟩
    exact .of_isEmpty _
  labels _ hq := hq.elim
  boundary _ _ _ hq := hq.elim
  forward _ _ _ _ _ hq := hq.elim
  inverse _ _ _ _ _ hq := hq.elim

include h in
theorem image_open : IsOpen (F '' box ε b V) := by
  rw [← range_restrict]
  exact h.embedding.isOpen_range

include h in
theorem boundary_image : F '' box ε b V ∩ (R).boundary M = A.j '' V := by
  ext p
  constructor
  · rintro ⟨⟨⟨s,q⟩,⟨hs,hq⟩,rfl⟩,hp⟩
    obtain rfl := (h.boundary s hs q hq).mp hp
    exact ⟨q,hq,(h.labels q hq).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨(0,q),⟨zero_mem_window ε h.positive,hq⟩,h.labels q hq⟩,A.boundary q⟩

include h in
theorem image_contains {K : Set N} (hK : K ⊆ V) : A.j '' K ⊆ F '' box ε b V := by
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨(0,q),⟨zero_mem_window ε h.positive,hK hq⟩,h.labels q (hK hq)⟩

end Collar
end Curvature.Einstein.Cap
