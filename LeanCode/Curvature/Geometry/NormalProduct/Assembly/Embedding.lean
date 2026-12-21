import Curvature.Geometry.Temporal.Basic

/-!
# Differential of the initial embedding at a time face

The left inverse obtained by projecting a smooth embedding chart
works with an arbitrary ambient model with corners. In particular
the time-zero level can lie entirely in the ambient boundary.

See `st:main:normal-product`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal

variable {E H M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace N] [ChartedSpace V N]
    {I : ModelWithCorners ℝ E H} {ι : N → M}

local notation "S" => 𝓘(ℝ,V)

theorem embedding_injective (hι : IsSmoothEmbedding S I ∞ ι) (x : N) :
    Function.Injective (mfderiv S I ι x) := by
  obtain ⟨K,h₁,h₂,H⟩ := hι.isImmersion.isImmersionAt x
  let L : E →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V K).comp H.equiv.symm.toContinuousLinearMap
  let c := H.codChart.extend I
  have he (z) (hz : z ∈ H.domChart.source) : L (c (ι z)) = H.domChart z := by
    have hs : z ∈ (H.domChart.extend S).source := by rwa [OpenPartialHomeomorph.extend_source]
    have hc := H.writtenInCharts ((H.domChart.extend S).map_source hs)
    change c (ι (H.domChart.symm (H.domChart z))) = H.equiv (H.domChart z,0) at hc
    rw [H.domChart.left_inv hz] at hc
    rw [hc]
    simp [L]
  let r := H.domChart.symm ∘ L ∘ c
  have hi : r ∘ ι =ᶠ[𝓝 x] id := by
    filter_upwards [H.domChart.open_source.mem_nhds H.mem_domChart_source] with y hy
    simp only [r,Function.comp_apply,he y hy,H.domChart.left_inv hy,id]
  have hc := H.codChart.contMDiffAt_extend H.codChart_mem_maximalAtlas H.mem_codChart_source
  have hm : L (c (ι x)) ∈ H.domChart.target := by
    rw [he x H.mem_domChart_source]
    exact H.domChart.map_source H.mem_domChart_source
  have hr : ContMDiffAt I S ∞ r (ι x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas H.domChart_mem_maximalAtlas hm).comp (ι x)
      (L.contDiff.contMDiff.contMDiffAt.comp (ι x) hc)
  have heq := hi.mfderiv_eq (I := S) (I' := S)
  rw [mfderiv_comp _ (hr.mdifferentiableAt (by simp))
    (hι.contMDiff.mdifferentiable (by simp) x),mfderiv_id] at heq
  exact (ContinuousLinearMap.leftInverse_of_comp heq).injective

end Curvature.Temporal
