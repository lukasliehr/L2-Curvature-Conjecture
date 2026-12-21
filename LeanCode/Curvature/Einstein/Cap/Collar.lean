import Curvature.Einstein.Cap.Collar.Construction
import Curvature.Einstein.Cap.Collar.Transport

/-!
# Common product neighbourhoods of a compact cap

The collar clause of `st:einstein-b:cap-matching:same-side`. A smooth
clock product gives an initial collar at the indicated end. The
restriction by one width and an open label patch identifies both
product coordinates under the matching isometry.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N M Q : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace Q] [ChartedSpace Space Q] {ε : ℝ} {A : Face N M ε}
    {J : Time.Domain} {t : M → ℝ} {Y : ℝ × Q → M} {c : J}

variable [IsManifold S ∞ N] [IsManifold S ∞ Q]

theorem normal_collar {g : BilinearField R M}
    [∀ s : J, ChartedSpace Space (Temporal.Leaf J t s)] {s₀ : J} {ι : Q → M}
    (h : Temporal.Space R g J t) (p : Temporal.ProductConclusion R g J t s₀ ι Y)
    (hc : ∀ q, t (A.j q) = c.val) (hi : Inward J c ε) :
    ∃ b : ℝ, Collar A b univ (fun z => Y (c.val+z.1,p.1.label (A.j z.2))) :=
  (ClockProduct.of_conclusion h p).collar hc hi

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P]
    {B : Face N P ε} {e : OpenPartialHomeomorph M P}

theorem LocalMatch.product_collar (h : LocalMatch A B e) (p : ClockProduct J t Y)
    (hc : ∀ q, t (A.j q) = c.val) (hi : Inward J c ε)
    {K : Set N} (hK : IsCompact K) (hs : A.j '' K ⊆ e.source) :
    let F := p.collarMap A c
    ∃ (b b' : ℝ) (V : Set N) (d : OpenPartialHomeomorph M P), Collar A b univ F ∧
      0 < b' ∧ b' ≤ b ∧ IsOpen V ∧ K ⊆ V ∧
      LocalMatch A B d ∧ Collar A b' V F ∧ Collar B b' V (d ∘ F) ∧
      d.source = F '' box ε b' V ∧ d.target = (d ∘ F) '' box ε b' V ∧
      A.j '' K ⊆ d.source ∧ B.j '' K ⊆ d.target ∧
      d.source ∩ (R).boundary M = A.j '' V ∧ d.target ∩ (R).boundary P = B.j '' V ∧
      d.source ⊆ e.source ∧ EqOn d e d.source := by
  obtain ⟨b,hb⟩ := p.collar hc hi
  obtain ⟨b',V,d,hd⟩ := h.collar hb hK hs
  exact ⟨b,b',V,d,hb,hd⟩

end Curvature.Einstein.Cap
