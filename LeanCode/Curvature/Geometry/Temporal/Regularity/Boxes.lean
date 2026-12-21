import Curvature.Geometry.Temporal.Parametrization
import Curvature.Geometry.ParameterRegularity.Local

/-!
# Locality of the parameter regularity condition

For `st:fd010-1:normal-regularity`, points at the two included ends
have relative product neighbourhoods with nondegenerate time intervals.
The same time germ computes each within-derivative on a smaller box.
-/

open Filter Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} (P : Parametrization I g J t F)
    {χ : OpenPartialHomeomorph N X} {a : M} {z : Model}

include P

theorem continuousOn : ContinuousOn F (J.carrier ×ˢ univ) := by
  rw [continuousOn_iff_continuous_restrict]
  let Z := J.carrier ×ˢ (univ : Set N)
  have hc : Continuous (fun z : Z => ((⟨z.val.1,z.property.1⟩ : J),z.val.2)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact P.embedding.continuous.comp hc

theorem inLabels_continuous (χ : OpenPartialHomeomorph N X) :
    ContinuousOn (inLabels F χ) (J.carrier ×ˢ χ.target) := by
  have hc : ContinuousOn (fun z : Model => χ.symm z.2) (J.carrier ×ˢ χ.target) :=
    χ.continuousOn_symm.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  exact P.continuousOn.comp (continuous_fst.continuousOn.prodMk hc) (fun _ hz => ⟨hz.1,trivial⟩)

theorem region_mem (hz : z ∈ region I J F χ a) :
    region I J F χ a ∈ 𝓝[J.carrier ×ˢ χ.target] z :=
  inter_mem self_mem_nhdsWithin ((P.inLabels_continuous χ z hz.1).preimage_mem_nhdsWithin
    (extChartAt_source_mem_nhds' hz.2))

theorem region_box (hz : z ∈ region I J F χ a) :
    ∃ (K : Set ℝ) (U : Set X), z ∈ K ×ˢ U ∧ K.OrdConnected ∧ (interior K).Nonempty ∧
      IsOpen U ∧ K ×ˢ U ⊆ region I J F χ a ∧ ∀ s ∈ K, K ∈ 𝓝[J.carrier] s := by
  obtain ⟨K,V,hz',hk,hk',hv,ht,_,hh⟩ :=
    Parameter.relative_box J.connected J.interior_nonempty χ.open_target hz.1 (P.region_mem hz)
  exact ⟨K,V,hz',hk,hk',hv,ht,hh⟩

end Curvature.Temporal.Parametrization
