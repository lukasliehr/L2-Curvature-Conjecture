import Curvature.Measure.ChartDensity.Induced

/-!
# Embedded submanifolds and positive metric densities

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`), and Part 6, Proposition
30.9 (`sc:coarea:volume`), part (v). A local smooth left inverse in a
slice chart proves injectivity of the differential of an embedding.
-/

open Filter MeasureTheory Set Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Curvature

open Chart

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
    {j : M → N} {g : BilinearField 𝓘(ℝ, F) N}

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- Slice charts of a smooth embedding supply a differentiable local
left inverse, so the differential is injective. -/
theorem embedding_mfderiv_injective (hj : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j) (p : M) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) j p) := by
  obtain ⟨K, h₁, h₂, h⟩ := hj.isImmersion.isImmersionAt p
  let L : F →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E K).comp h.equiv.symm.toContinuousLinearMap
  have he (z) (hz : z ∈ h.domChart.source) : L (h.codChart (j z)) = h.domChart z := by
    have hzs : z ∈ (h.domChart.extend 𝓘(ℝ, E)).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have hc := h.writtenInCharts ((h.domChart.extend 𝓘(ℝ, E)).map_source hzs)
    change h.codChart (j (h.domChart.symm (h.domChart z))) = h.equiv (h.domChart z, 0) at hc
    rw [h.domChart.left_inv hz] at hc
    rw [hc]
    simp [L]
  let r := h.domChart.symm ∘ L ∘ h.codChart
  have hi : r ∘ j =ᶠ[𝓝 p] id := by
    filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with z hz
    simp only [r, Function.comp_apply, he z hz, h.domChart.left_inv hz, id]
  have hc := contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source
  have hh : L (h.codChart (j p)) ∈ h.domChart.target := by
    rw [he p h.mem_domChart_source]
    exact h.domChart.map_source h.mem_domChart_source
  have hr : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r (j p) :=
    (contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hh).comp (j p)
      (L.contDiff.contMDiff.contMDiffAt.comp (j p) hc)
  have heq := hi.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp p (hr.mdifferentiableAt (by simp))
    (hj.contMDiff.mdifferentiable (by simp) p), mfderiv_id] at heq
  exact (ContinuousLinearMap.leftInverse_of_comp heq).injective

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Every nondegenerate induced field is a smooth metric, including for
an indefinite ambient metric. -/
theorem smooth_embedded_metric (hg : SmoothMetric 𝓘(ℝ, F) g)
    (hj : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j)
    (hnd : ∀ p, Function.Injective (inducedField 𝓘(ℝ, E) 𝓘(ℝ, F) j g p)) :
    SmoothMetric 𝓘(ℝ, E) (inducedField 𝓘(ℝ, E) 𝓘(ℝ, F) j g) :=
  smooth_inducedField hg (hj.contMDiff.mdifferentiable (by simp))
    (chartExtensions_of_smooth hj.contMDiff) hnd

/-- Positive definiteness of the ambient metric implies positive
definiteness and hence nondegeneracy of the induced metric. -/
theorem smooth_embedded_metric_of_positive (hg : SmoothMetric 𝓘(ℝ, F) g)
    (hj : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ j)
    (hpos : ∀ p u, u ≠ 0 → 0 < g p u u) :
    SmoothMetric 𝓘(ℝ, E) (inducedField 𝓘(ℝ, E) 𝓘(ℝ, F) j g) ∧
    ∀ p u, u ≠ 0 → 0 < inducedField 𝓘(ℝ, E) 𝓘(ℝ, F) j g p u u := by
  have hi := embedding_mfderiv_injective hj
  refine ⟨smooth_embedded_metric hg hj (inducedField_nondegenerate_of_positive hpos hi), ?_⟩
  intro p v hv
  exact hpos _ _ (fun he ↦ hv (hi p (he.trans (map_zero _).symm)))

end

/-- For an induced positive metric the weight is the square root of the
determinant of the ambient Gram matrix on the included chart columns. -/
theorem induced_density {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K M N : Type*} [TopologicalSpace H] [TopologicalSpace K]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N} (X : MetricCoordinates I M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    (hg : SmoothMetric I (inducedField I J j g))
    (hpos : ∀ p u, u ≠ 0 → 0 < inducedField I J j g p u u)
    {y : E} (hy : y ∈ X.source) :
    X.density b (inducedField I J j g) y =
      Real.sqrt (Matrix.of fun i k ↦ g (j (X.toFun y))
        (mfderiv I J j (X.toFun y) (X.paramD y (b i)))
        (mfderiv I J j (X.toFun y) (X.paramD y (b k)))).det := by
  have hs : ∀ u v, X.form (inducedField I J j g) y u v =
      X.form (inducedField I J j g) y v u := fun u v ↦ hg.symm _ _ _
  have hp : ∀ v, v ≠ 0 → 0 < X.form (inducedField I J j g) y v v :=
    fun v hv ↦ hpos _ _ (fun he ↦ hv (X.paramD_injective hy (he.trans (map_zero _).symm)))
  rw [MetricCoordinates.density, metricDensity_of_positive b hs hp]
  congr 2
  ext i k
  rw [gram_apply, OrthonormalBasis.coe_toBasis]
  rfl

end Curvature
