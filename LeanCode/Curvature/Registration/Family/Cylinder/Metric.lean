import Curvature.Registration.Family.Geometry.Coordinates
import Curvature.Geometry.NormalLapse.Transport

/-!
# Metric germs in the full terminal product

For Definition 125.5(ii) (`st:fm188-1:family`), use the metric
representatives of the normal product at every point of the closed
unit slab. Ricci transport imposes vacuum at the given point only.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

namespace UnitSlab

variable (R : UnitSlab true) {z : Model}

abbrev ProductPatch :=
  NormalLapse.Patch A R.g R.J R.τ R.Y (chartAt X (0:X))

theorem patch_at (hz : z ∈ SpatialCap.slab) : ∃ C : R.ProductPatch, z ∈ C.W := by
  obtain ⟨C,hC⟩ := R.product.patch (chart_mem_maximalAtlas (0:X))
    (s := z.1) hz.1 (x := z.2) (mem_univ _)
  exact ⟨C,hC⟩

theorem patch_frame (C : R.ProductPatch) (hz : z ∈ SpatialCap.slab) (hw : z ∈ C.W) (u : Model) :
    fderiv ℝ C.R.f z u = chartD A C.a (R.Y z) (R.frame z.1 z.2 u) :=
  DFunLike.congr_fun (Scalar.frame_chart R.product (chart_mem_maximalAtlas (0:X))
    (s := z.1) hz.1 (x := z.2) (mem_univ _) C.R (C.sub hw)).symm u

theorem patch_metric (C : R.ProductPatch) : EqOn C.B R.coordMetric (SpatialCap.slab ∩ C.W) := by
  intro z hz
  have hm := C.metric z.1 hz.1.1 z.2 (mem_univ _) hz.2
  have he : C.R.f z = extChartAt A C.a (R.Y z) :=
    C.R.agrees z.1 hz.1.1 z.2 (mem_univ _) (C.sub hz.2)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [C.pull.metric z hz,R.patch_frame C hz.1 hz.2,R.patch_frame C hz.1 hz.2,he,
    hm.eval hm.source hm.mem]
  rfl

theorem coordMetric_germ (hz : z ∈ SpatialCap.slab) :
    ∃ (U : Set Model) (G : Model → Chart.Form Model), z ∈ U ∧ Chart.IsMetricOn G U ∧
      EqOn G R.coordMetric (SpatialCap.slab ∩ U) ∧ Chart.ricci G z = 0 := by
  obtain ⟨C,hC⟩ := R.patch_at hz
  exact ⟨C.W,C.B,hC,C.pull.source,R.patch_metric C,
    C.vacuum R.product R.slab.vacuum hz.1 (x := z.2) (mem_univ _) hC⟩

end UnitSlab
end Curvature.Registration
