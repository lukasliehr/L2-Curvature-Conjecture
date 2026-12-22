import Curvature.Optical.Massive.Blocks.Sobolev
import Curvature.Optical.Hodge.Operators

/-!
# Massive block data on an oriented plane

Definition `st:fd110-1:blocks`. The two blocks are `block₁` and
`block₂`. The operation `Block.extra` adds a covector slot with its
product connection. The metric identities `metric₁`, `metric₂` and
`Block.Metric.extra` supply the Sobolev graphs and interpolation norms
on all four spaces. The construction applies before any smallness
assumption is made.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 500000

variable (P : Plane)

theorem area_pair₁ (u v : Area P W₁) :
    ⟪v,u⟫_ℂ = ∫ x, ((∑ i, (u x).ofLp.1 i * conj ((v x).ofLp.1 i)) +
      ∑ i, (u x).ofLp.2 i * conj ((v x).ofLp.2 i)) ∂P.area := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => pair₁ (u x) (v x))

theorem block₁_core {z w : Area P W₁} :
    (z,w) ∈ (block₁.core P).graph ↔
      ∃ u : X → W₁, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ⇑z =ᵐ[P.area] u ∧
        ⇑w =ᵐ[P.area] fun x => WithLp.toLp 2
          (D₁ P (fun y => (u y).ofLp.2) x,D₁Star P (fun y => (u y).ofLp.1) x) := by
  rw [block₁.mem_graph_core]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [show block₁.expr P u = _ from funext (fun x =>
    block₁_expr P (hu.differentiable (by simp) x))]
  rfl

namespace Block

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W] (D : Block W)

theorem extra_core {z w : Area P (Extra W)} :
    (z,w) ∈ (D.extra.core P).graph ↔
      ∃ u : X → Extra W, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ ⇑z =ᵐ[P.area] u ∧
        ⇑w =ᵐ[P.area] fun x => WithLp.toLp 2 fun j =>
          D.A (WithLp.toLp 2 fun i => D.extra.grad P u x i j) :=
  D.extra.mem_graph_core P

end Block
end Curvature.Optical.Massive
