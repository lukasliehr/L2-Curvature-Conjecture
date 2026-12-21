import Curvature.Einstein.Cap.Gluing.Restrict
import Curvature.Einstein.Cap.Spacelike
import Curvature.Registration.SegmentJet

/-!
# Agreement of the local cap isometries

For `st:einstein-b:cap-matching:same-side`, the differential on the
tangent directions is fixed by the common cap labels. Its value on the
remaining normal direction is prescribed too. Equality of the resulting
full first jets gives equality of the local germs.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Einstein.Cap.LocalMatch

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}
    {A : Face N M ε} {B : Face N P ε} {e e' : OpenPartialHomeomorph M P}
    {p : N} (h : LocalMatch A B e)

include h

theorem tangent (hp : A.j p ∈ e.source) (v : TangentSpace S p) :
    mfderiv R R e (A.j p) (mfderiv S R A.j p v) = mfderiv S R B.j p v := by
  have he : e ∘ A.j =ᶠ[𝓝 p] B.j := by
    filter_upwards [A.smooth.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hp)] with y hy
    exact h.labels y hy
  rw [← mfderiv_comp_apply _ (h.isometry.differentiable hp)
    (A.smooth.mdifferentiable (by simp) p),he.mfderiv_eq (I := S) (I' := R)]
  rfl

variable [IsManifold S ∞ N] (h' : LocalMatch A B e')
include h'

theorem sameJet (hp : A.j p ∈ e.source) (hp' : A.j p ∈ e'.source) :
    Registration.SameJet R R e e' (A.j p) := by
  refine ⟨(h.labels _ hp).trans (h'.labels _ hp').symm,ContinuousLinearMap.ext fun v => ?_⟩
  obtain ⟨w,c,rfl⟩ := A.decompose p v
  erw [map_add,map_smul,h.tangent hp,h.normal p hp,map_add,map_smul,h'.tangent hp',h'.normal p hp']

theorem agree (hp : A.j p ∈ e.source) (hp' : A.j p ∈ e'.source) :
    ⇑e =ᶠ[𝓝 (A.j p)] e' :=
  h.isometry.germ h'.isometry A.metric.toSmoothMetric B.metric.toSmoothMetric rfl hp hp'
    (h.sameJet h' hp hp')

end Curvature.Einstein.Cap.LocalMatch
