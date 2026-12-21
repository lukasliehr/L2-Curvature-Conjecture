import Curvature.Einstein.Cap.Basic
import Curvature.Registration.SegmentJet.Basic

/-!
# Relative open isometries matching given cap labels

A local map carries the open directions of both time cones, and
its inverse has the same smooth chart extension convention at a face.

See `st:einstein-b:cap-matching:same-side`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)
variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}

structure LocalMatch (A : Face N M ε) (B : Face N P ε) (e : OpenPartialHomeomorph M P) : Prop where
  isometry : Registration.IsometryOn R R A.g B.g e.source e
  inverse : Registration.IsometryOn R R B.g A.g e.target e.symm
  future : ∀ p ∈ e.source, ∀ v, A.o.future p v ↔ B.o.future (e p) (mfderiv R R e p v)
  source : e.source ∩ (R).boundary M ⊆ range A.j
  boundary : ∀ p ∈ e.source, (R).IsBoundaryPoint p ↔ (R).IsBoundaryPoint (e p)
  labels : ∀ x, A.j x ∈ e.source → e (A.j x) = B.j x
  normal : ∀ x, A.j x ∈ e.source → mfderiv R R e (A.j x) (A.T x) = B.T x

namespace LocalMatch

variable {A : Face N M ε} {B : Face N P ε} {e : OpenPartialHomeomorph M P}
    (h : LocalMatch A B e)

include h in
theorem target : e.target ∩ (R).boundary P = B.j '' (A.j ⁻¹' e.source) := by
  ext q
  constructor
  · rintro ⟨hq,hb⟩
    obtain ⟨p,hp,rfl⟩ := e.surjOn hq
    obtain ⟨x,rfl⟩ := h.source ⟨hp,(h.boundary p hp).mpr hb⟩
    exact ⟨x,hp,(h.labels x hp).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨h.labels x hx ▸ e.map_source hx,B.boundary x⟩

end LocalMatch
end Curvature.Einstein.Cap
