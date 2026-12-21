import Curvature.Geometry.TimeCut.Leaf.Spatial

/-!
# Temporal spacetime on the full restriction

For `st:finite-P1:cauchy-restriction`, the level identification respects
both tangent inclusions and is an isometry of the induced leaf metrics.
The restricted clock has the prescribed image and the level atlas comes
from actual smooth flattening charts, even at a new time face.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.TimeCut.Structure
open Temporal (Leaf)
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {t : M → ℝ} {K J : Time.Domain}
    (C : Structure I t K)

local notation "R" => (𝓡∂ 4)
local notation "S" => 𝓘(ℝ,X)

theorem interior_iff (p : Cut t K) : letI := C.charts
    (R).IsInteriorPoint p ↔ t p.val ∈ interior K.carrier := by
  letI := C.charts
  rw [(R).isInteriorPoint_iff_not_isBoundaryPoint,C.boundary,K.ends_iff,not_or]
  let s : K := ⟨t p.val,p.property⟩
  change _ ↔ s.val ∈ interior K.carrier
  rw [K.interior_iff,K.mem_lowerEnd_iff,K.mem_upperEnd_iff]

variable [FiniteDimensional ℝ E] {g : BilinearField I M}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Temporal.Space I g J t) (hK : K.carrier ⊆ J.carrier)

include h

theorem leaf_smooth (s : K) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    ContMDiff S R ∞ (Temporal.inclusion K (restricted t K) s) := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  apply C.corestrict le_rfl
  exact (h.slab.smooth (K.inclusion hK s)).comp (leafDiffeomorph (t := t) hK s).contMDiff

theorem leaf_deriv (s : K) (z : Leaf K (restricted t K) s) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    ∀ v : TangentSpace S z,
      mfderiv R I Subtype.val z.val (mfderiv S R (Temporal.inclusion K (restricted t K) s) z v) =
        mfderiv S I (Temporal.inclusion J t (K.inclusion hK s)) (leafDiffeomorph hK s z)
          (mfderiv S S (leafDiffeomorph hK s) z v) := by
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) hK
  intro v
  let e := leafDiffeomorph (t := t) hK s
  have he := mfderiv_comp_apply z (C.smooth.mdifferentiable (by simp) z.val)
    ((C.leaf_smooth h hK s).mdifferentiable (by simp) z) v
  have he' := mfderiv_comp_apply z ((h.slab.smooth (K.inclusion hK s)).mdifferentiable
    (by simp) (e z)) (e.mdifferentiable (by simp) z) v
  exact he.symm.trans he'

theorem leaf_immersion (s : K) (z : Leaf K (restricted t K) s) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    Function.Injective (mfderiv S R (Temporal.inclusion K (restricted t K) s) z) := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  letI := leafManifold (t := t) hK
  intro u v huv
  let e := leafDiffeomorph (t := t) hK s
  apply (e.mfderivToContinuousLinearEquiv (by simp) z).injective
  apply h.slab.immersion (K.inclusion hK s) (e z)
  exact (C.leaf_deriv h hK s z u).symm.trans
    ((congrArg (mfderiv R I Subtype.val z.val) huv).trans (C.leaf_deriv h hK s z v))

theorem leaf_isometry (s : K) :
    letI := C.charts
    letI := leafCharts (t := t) hK
    inducedField S R (Temporal.inclusion K (restricted t K) s) (C.metric g) =
      inducedField S S (leafDiffeomorph hK s)
        (inducedField S I (Temporal.inclusion J t (K.inclusion hK s)) g) := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  funext z
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg₂ (fun a b => g z.val.val a b) (C.leaf_deriv h hK s z u) (C.leaf_deriv h hK s z v)

variable [IsManifold I 1 M]

theorem temporalSpace : letI := C.charts
    letI := leafCharts (t := t) hK
    Temporal.Space R (C.metric g) K (restricted t K) := by
  letI := C.charts
  letI := leafCharts (t := t) hK
  refine ⟨?_,clock_range h hK,C.atlas,C.flatten h hK⟩
  refine ⟨by simp, h.slab.spatial,C.lorentzian h.slab.metric,h.slab.clock.comp
      (C.smooth.of_le (by simp)),?_,fun p => p.property,C.interior_iff,?_,
    fun _ => Topology.IsEmbedding.subtypeVal,C.leaf_smooth h hK,C.leaf_immersion h hK⟩
  · intro p
    exact (C.clockSquare h.slab.metric h.slab.clock p).trans_lt (h.slab.timelike p.val)
  · intro s
    exact Subtype.range_val

end Curvature.TimeCut.Structure
