import Curvature.Einstein.Cap.Match

/-!
# Restricting a matching isometry

For `st:einstein-b:cap-matching:same-side`, both directions of the
isometry and the given cap identifications survive restriction to
any smaller relative open source.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap.LocalMatch

local notation "R" => (𝓡∂ 4)

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}
    {A : Face N M ε} {B : Face N P ε} {e : OpenPartialHomeomorph M P}

theorem restrict (h : LocalMatch A B e) (V : Set M) :
    LocalMatch A B (e.restr V) where
  isometry := h.isometry.restrict (e.restr V).open_source (fun _ hx => hx.1)
  inverse := h.inverse.restrict (e.restr V).open_target (fun _ hx => hx.1)
  future p hp := h.future p hp.1
  source := fun _ hx => h.source ⟨hx.1.1,hx.2⟩
  boundary p hp := h.boundary p hp.1
  labels q hq := h.labels q hq.1
  normal q hq := h.normal q hq.1

theorem restrOpen (h : LocalMatch A B e) (V : Set M) (ho : IsOpen V) :
    LocalMatch A B (e.restrOpen V ho) := by
  have he : e.restrOpen V ho = e.restr V := by
    apply OpenPartialHomeomorph.ext
    · intro x; rfl
    · intro x; rfl
    change e.source ∩ V = e.source ∩ interior V
    rw [ho.interior_eq]
  rw [he]
  exact h.restrict V

end Curvature.Einstein.Cap.LocalMatch
