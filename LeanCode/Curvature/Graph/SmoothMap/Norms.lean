import Curvature.Graph.SmoothMap.Rows

/-!
# Normed structures for iterated coefficient operators

Use the ambient normed structures throughout, caching the instances
for the repeated derivative types.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}

@[reducible] scoped instance jetGroup : NormedAddCommGroup Jet := inferInstance
@[reducible] scoped instance jetSpace : NormedSpace ℝ Jet := inferInstance

@[reducible] scoped instance jetOpGroup : NormedAddCommGroup (Jet →L[ℝ] G) := inferInstance
@[reducible] scoped instance jetOpSpace : NormedSpace ℝ (Jet →L[ℝ] G) := inferInstance

@[reducible] scoped instance arrayGroup : NormedAddCommGroup (P.Arrays β G) := inferInstance
@[reducible] scoped instance arraySpace : NormedSpace ℝ (P.Arrays β G) := inferInstance

@[reducible] scoped instance arrayOpGroup :
    NormedAddCommGroup (E →L[ℝ] P.Arrays β G) := inferInstance
@[reducible] scoped instance arrayOpSpace :
    NormedSpace ℝ (E →L[ℝ] P.Arrays β G) := inferInstance

namespace Input
variable (j : Input P β E C)
include j in
theorem nonneg : 0 ≤ C := zero_le_one.trans j.one
end Input

end Curvature.Graph.SmoothMap
