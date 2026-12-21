import Curvature.Einstein.Cap.Local.Labels
import Curvature.Einstein.Cap.Local.Orientation
import Curvature.Einstein.Cap.Normal

/-!
# Local isometry between two compatible caps

Step 2 of `st:einstein-b:cap-matching:same-side`. In the common
normal coordinates the vacuum metrics have equal Cauchy data. The
harmonic comparison fixes the cap to first order. Its pullback to
the manifolds preserves labels, normals and the future cones.
-/

open Filter Module Set Metric IsManifold Manifold
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Cap

open Sobolev (axis)
open Registration (IsometryOn)
local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,Space)

variable {N M P : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace M] [ChartedSpace Half M] [IsManifold R ∞ M]
    [TopologicalSpace P] [ChartedSpace Half P] [IsManifold R ∞ P] {ε : ℝ}
    {A : Face N M ε} {B : Face N P ε} {p : N}


/-- Match the two relative neighborhoods obtained from any pair of
normal charts with the given common labels. -/
theorem Compatible.local_of_normal (h : Compatible A B) (a : Normal A p) (b : Normal B p) :
    ∃ e : OpenPartialHomeomorph M P, A.j p ∈ e.source ∧ LocalMatch A B e := by
  obtain ⟨H,c⟩ := Local.normal_comparison h a b
  have hc := c.center_mem
  obtain ⟨hi,hj⟩ := c.isometry
  have hn : B.o.future (c.homeo (A.j p)) (mfderiv R R c.homeo (A.j p) (A.T p)) := by
    rw [c.normal _ hc,c.labels _ hc]
    exact B.future p
  have hf := DivCurl.TimeOrientation.transport_near A.metric B.metric hi hc (A.future p) hn
  obtain ⟨V,hsub,ho,hV⟩ := mem_nhds_iff.mp hf
  let e := c.homeo.restrOpen V ho
  exact ⟨e,⟨hc,hV⟩,{
    isometry := hi.restrict e.open_source fun _ hx => hx.1
    inverse := hj.restrict e.open_target fun _ hx => hx.1
    future := fun _ hx => hsub hx.2
    source := fun _ hx => c.source_boundary ⟨hx.1.1,hx.2⟩
    boundary := fun _ hx => c.boundary _ hx.1
    labels := fun _ hx => c.labels _ hx.1
    normal := fun _ hx => c.normal _ hx.1 }⟩

theorem Compatible.local_match [IsManifold S ∞ N] (h : Compatible A B) (p : N) :
    ∃ e : OpenPartialHomeomorph M P, A.j p ∈ e.source ∧ LocalMatch A B e :=
  h.local_of_normal (A.normalChart p) (B.normalChart p)

end Curvature.Einstein.Cap
