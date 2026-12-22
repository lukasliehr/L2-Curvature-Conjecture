import Curvature.Optical.Massive.Lists.Maps

/-!
# Order-one membership tested on every summand
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive.Projection

open Sharp (X)
open Sharp.Frame (Leaf)
open scoped Sharp.Frame.Leaf
open Graph (lift pack inclusion)
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 160000

variable {ι : Type*} [Fintype ι] {K : ℝ} {p q : ι → ℕ} {L : Leaf K} (R : Projection L p q)

theorem membership (x : R.Pivot) :
    x ∈ Set.range R.iota ↔ ∀ i, Sums.part i x.val ∈ Set.range (L.include₁ (p i + q i)) := by
  constructor
  · rintro ⟨u,rfl⟩ i
    exact ⟨u.val i,(Graph.inclusion_part L u.val i).symm⟩
  · intro h
    choose v hv using h
    let u : FullGraph L p q := WithLp.toLp 2 v
    have he : inclusion L p q u = x.val :=
      Sums.ext fun i => (Graph.inclusion_part L u i).trans (hv i)
    exact ⟨⟨u,(R.domain_iff _).mpr (he.symm ▸ x.property)⟩,Subtype.ext he⟩

theorem pivot_sq (x : R.Pivot) : ‖x‖^2 = ∑ i, ‖Sums.part i x.val‖^2 := Sums.norm_sq x.val
theorem graph_sq (u : R.Domain) : ‖u‖^2 = ∑ i, ‖u.val i‖^2 := Graph.norm_sq L u.val


end Curvature.Optical.Massive.Projection
