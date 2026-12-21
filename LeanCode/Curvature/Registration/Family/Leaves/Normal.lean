import Curvature.Registration.Family.Leaves.Basic
import Curvature.Geometry.InclusionScaling

/-!
# The future normal at a registered cap

For st:fd188-2:caps the physical inclusion preserves the causal
orientation. Transfer the graph normal by the ambient differential
and test orthogonality using surjectivity of the leaf differential.
The scaled future unit normal is then unique.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

open Temporal (inclusion)
open TopologicalSpace

namespace FamilyGeometry
variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

variable {z : Model} {u : Model}

theorem cut_future (hz : z ∈ G.domain) (hu : R.coordMetric z u u = -1)
    (hf : R.coordMetric z (R.coordT z) u < 0) :
    W.slab.slab.orientation.future (G.Φ z) (G.cutD z u) := by
  apply (G.oriented z hz u).mpr
  have hh : R.C.orientation.future (R.Y z) (R.T (R.Y z)) := by
    rw [← R.slab.orientation_eq]
    exact R.slab.slab.normal_future _
  apply (DivCurl.TimeOrientation.future_iff_reference R.slab.metric hh _).mpr
  rw [R.coordMetric_apply,R.coordT_push (G.domain_sub hz)] at hf
  exact ⟨hu.trans_lt neg_one_lt_zero,(R.slab.metric.symm _ _ _).trans_lt hf⟩

theorem physical_directed (hz : z ∈ G.domain) (hu : R.coordMetric z u u = -1)
    (hf : R.coordMetric z (R.coordT z) u < 0) :
    ((W.r^2)⁻¹ • W.g) (G.Φ z).val (G.physicalD z u)
      (W.r • Curvature.normal W.I W.g W.t (G.Φ z).val) < 0 := by
  have hh := W.slab.slab.normal_future (G.Φ z)
  have hc := ((DivCurl.TimeOrientation.future_iff_reference W.slab.metric hh _).mp
    (G.cut_future hz hu hf)).2
  rw [← W.push_normal]
  exact hc

namespace CapMap
variable {G} {s : W.J} {f : X → ℝ} {P : X → W.Original s} {D : Set X}
    (c : G.CapMap s f P D) {x : X}

include c in
theorem push_normal (hx : x ∈ D) (hu : R.coordMetric (f x,x) u u = -1)
    (hf : R.coordMetric (f x,x) (R.coordT (f x,x)) u < 0)
    (ho : ∀ v, R.coordMetric (f x,x) u (column (fderiv ℝ f x) v) = 0) :
    G.physicalD (f x,x) u = W.r • Curvature.normal W.I W.g W.t (P x).val := by
  let L := (W.dev.space.spacelike s).rescale W.scale
  have hz : (f x,x) ∈ G.domain := c.maps hx
  have hp := c.agrees x hx
  have hunit : ((W.r^2)⁻¹ • W.g) (P x).val
      (G.physicalD (f x,x) u) (G.physicalD (f x,x) u) = -1 := by
    rw [← hp,G.physical_metric hz,hu]
  apply L.normal_unique (P x) _ hunit
  · intro w
    obtain ⟨v,hv⟩ := c.parameter.chart.paramD_surjective hx w
    rw [c.parameter.chart_deriv hx] at hv
    have hh := (c.tangent hx v).symm.trans
      (congrArg (mfderiv S W.I (inclusion W.J.toDomain W.t s) (P x)) hv)
    change ((W.r^2)⁻¹ • W.g) (P x).val (G.physicalD (f x,x) u)
      (mfderiv S W.I (inclusion W.J.toDomain W.t s) (P x) w) = 0
    rw [← hh,← hp,G.physical_metric hz,ho]
  · apply (DivCurl.TimeOrientation.future_iff_reference L.ambient (L.future (P x)) _).mpr
    refine ⟨hunit.trans_lt neg_one_lt_zero,?_⟩
    change ((W.r^2)⁻¹ • W.g) (P x).val (G.physicalD (f x,x) u)
      (W.r • Curvature.normal W.I W.g W.t (P x).val) < 0
    rw [← hp]
    exact G.physical_directed hz hu hf

end CapMap
end FamilyGeometry
end Curvature.Registration
