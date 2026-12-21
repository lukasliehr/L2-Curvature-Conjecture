import Curvature.Introduction.Development.Atlas.Basic
import Curvature.Introduction.Development.Atlas.Weights
import Curvature.Geometry.Temporal.Leaf
import Curvature.Geometry.InclusionScaling.Regular
import Curvature.Geometry.IsometricPullbacks.Regularity

/-!
# Weighted continuity of a spacetime end atlas

Definition 137.4 (`st:main:admissible`). The metric and second form
use one slice chart at each time. The classes in the product are
defined on the full open exterior and use restricted Lebesgue measure.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Space.EndAtlas
open Harmonic (X)
open Weighted (MemWeighted exterior)
open Initial (endSquare)

local notation "S" => 𝓘(ℝ,X)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)]
    {h : Space I g J t} {U : Set J} (A : h.EndAtlas U)

/-- Cartesian metric difference from the identity. -/
def metricArray (s : U) : X → EndChart.Array :=
  (A.slice s).metricArray (inducedField S I (inclusion J t s.val) g)

variable [IsManifold I ∞ M] [∀ s : J, IsManifold S ∞ (Leaf J t s)]

/-- Cartesian second fundamental form. -/
def secondArray (s : U) : X → EndChart.Array :=
  (A.slice s).array (h.spacelike s.val).k

theorem metricArray_smooth (s : U) :
    ContDiffOn ℝ ∞ (A.metricArray s) (exterior 1) :=
  (A.slice s).metricArray_smooth (h.slab.slice_metric s.val)

theorem secondArray_smooth (s : U) :
    ContDiffOn ℝ ∞ (A.secondArray s) (exterior 1) :=
  (A.slice s).array_smooth ((Tensor.regularOn_ofFormField_iff Initial.basis).mp
    (IsometricPullback.regular_of_coarea Initial.basis
      ((h.spacelike s.val).k_regular Initial.basis)))

/-- Joint continuity of the two Hilbert classes in their full exterior norms. -/
structure WeightedContinuous : Prop where
  metric : ∀ s, MemWeighted (exterior 1) 2 (-1/2) (A.metricArray s)
  second : ∀ s, MemWeighted (exterior 1) 1 (-3/2) (A.secondArray s)
  continuous : Continuous (fun s => ((metric s).toHs ℝ,(second s).toHs ℝ))

/-- The spatial-derivative criterion for a continuous weighted atlas.
All the sums are extended nonnegative integrals. -/
theorem weightedContinuous_iff :
    A.WeightedContinuous ↔
      (∀ s, endSquare 2 (-1/2) (A.metricArray s) < ⊤) ∧
      (∀ s, endSquare 1 (-3/2) (A.secondArray s) < ⊤) ∧
      (∀ s, Tendsto (fun r => endSquare 2 (-1/2) (A.metricArray r - A.metricArray s))
        (𝓝 s) (𝓝 0)) ∧
      (∀ s, Tendsto (fun r => endSquare 1 (-3/2) (A.secondArray r - A.secondArray s))
        (𝓝 s) (𝓝 0)) := by
  constructor
  · intro w
    exact ⟨fun s => (Initial.mem_end_iff (A.metricArray_smooth s)).mp (w.metric s),
      fun s => (Initial.mem_end_iff (A.secondArray_smooth s)).mp (w.second s),
      (Initial.continuous_end_iff w.metric A.metricArray_smooth).mp w.continuous.fst,
      (Initial.continuous_end_iff w.second A.secondArray_smooth).mp w.continuous.snd⟩
  · rintro ⟨hf,hq,cf,cq⟩
    have hm := fun s => (Initial.mem_end_iff (A.metricArray_smooth s)).mpr (hf s)
    have hs := fun s => (Initial.mem_end_iff (A.secondArray_smooth s)).mpr (hq s)
    exact ⟨hm,hs,((Initial.continuous_end_iff hm A.metricArray_smooth).mpr cf).prodMk
      ((Initial.continuous_end_iff hs A.secondArray_smooth).mpr cq)⟩

end Curvature.Temporal.Space.EndAtlas
