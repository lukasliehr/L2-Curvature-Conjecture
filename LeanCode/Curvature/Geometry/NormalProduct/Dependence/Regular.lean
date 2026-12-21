import Curvature.Geometry.NormalProduct.Dependence.Labels
import Curvature.Geometry.ParameterRegularity.Local

/-!
# Mixed derivatives of the normal product

For `st:main:normal-product`, each smooth product representative gives
all spatial words and their first within-time derivatives. Locality on
boxes transfers the result to the complete chart region.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.LabelRep
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N]
    {I : ModelWithCorners ℝ E H} {J : Time.Domain} {F : ℝ × N → M}
    {χ : OpenPartialHomeomorph N X} {a : M}

theorem regular (hrep : ∀ s ∈ J.carrier, ∀ x ∈ χ.source,
    F (s,x) ∈ (extChartAt I a).source → ∃ R : LabelRep I J F χ a, (s,χ x) ∈ R.D) :
    Parameter.OnBoxes (region I J F χ a) (extChartAt I a ∘ inLabels F χ) := by
  apply Parameter.OnBoxes.of_local
  rintro ⟨s,y⟩ ⟨⟨hs,hy⟩,ha⟩
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  have he : F (s,x) ∈ (extChartAt I a).source := by
    simpa only [mem_preimage,inLabels,χ.left_inv hx] using ha
  obtain ⟨R,hm⟩ := hrep s hs x hx he
  refine ⟨region I J F χ a ∩ R.D,
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (R.isOpen.mem_nhds hm)),?_⟩
  intro K V hK hn hv hsub
  apply (Parameter.Regular.of_smooth hK hn hv R.isOpen R.smooth (hsub.trans inter_subset_right)).congr
  rintro ⟨r,z⟩ hz
  obtain ⟨hz',hR⟩ := hsub hz
  obtain ⟨u,hu,rfl⟩ := χ.surjOn (show z ∈ χ.target from hz'.1.2)
  simpa only [Function.comp_apply,inLabels,χ.left_inv hu] using (R.agrees _ hz'.1.1 u hu hR).symm

end Curvature.Temporal.LabelRep
