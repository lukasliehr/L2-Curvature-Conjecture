import Curvature.Measure.Coarea.FoliationChart.Volume
import Curvature.Geometry.InverseMetric

/-!
# Compact chart bounds and the zero-dimensional case

`st:fd006-1:chart-volume`. The extremal constants are chosen on the
given compact set, with the unit covectors included for the comparison
of norms. If there are no unit covectors the comparison is trivial.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix
noncomputable section

namespace Curvature.Coarea

private theorem positive_bounds {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} {K : Set Z}
    (hk : IsCompact K) (hc : ContinuousOn f K) (hp : ∀ x ∈ K, 0 < f x) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ K, c ≤ f x ∧ f x ≤ C := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨1,1,one_pos,one_pos,by simp [h]⟩
  obtain ⟨p,hp',h₁⟩ := hk.exists_isMinOn h hc
  obtain ⟨q,hq',h₂⟩ := hk.exists_isMaxOn h hc
  exact ⟨f p,f q,hp p hp',hp q hq',fun x hx => ⟨h₁ hx,h₂ hx⟩⟩

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : BilinearField 𝓘(ℝ,E) M} {χ : OpenPartialHomeomorph M E}
    {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (hg : IsRiemannian 𝓘(ℝ,E) g) (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)

include hg hχ

theorem chart_density_bounds {K : Set E} (hk : IsCompact K) (hs : K ⊆ χ.target) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K,
      c ≤ √(Chart.gram (Atlas.coefficients χ g y) b.toBasis).det ∧
      √(Chart.gram (Atlas.coefficients χ g y) b.toBasis).det ≤ C := by
  have he := positive_bounds hk ((density_continuous b hg hχ).mono hs)
    (fun _ hy => density_positive b hg hχ (hs hy))
  obtain ⟨c,C,hc,hC,h⟩ := he
  refine ⟨c,C,hc,hC,fun y hy => ?_⟩
  rw [← density_formula b hg hχ (hs hy)]
  exact h y hy

theorem chart_covector_bounds {K : Set E} (hk : IsCompact K) (hs : K ⊆ χ.target) :
    let G := fun y => Chart.gram (Atlas.coefficients χ g y) b.toBasis
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ y ∈ K, ∀ v : EuclideanSpace ℝ (Fin d),
      c * ‖v‖ ≤ √(v.ofLp ⬝ᵥ (G y)⁻¹ *ᵥ v.ofLp) ∧
      √(v.ofLp ⬝ᵥ (G y)⁻¹ *ᵥ v.ofLp) ≤ C * ‖v‖ := by
  intro G
  let W := K ×ˢ sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  let F (z : E × EuclideanSpace ℝ (Fin d)) := √(z.2.ofLp ⬝ᵥ (G z.1)⁻¹ *ᵥ z.2.ofLp)
  have hc : ContinuousOn F W := by
    have hi (i j) : ContinuousOn (fun z : E × EuclideanSpace ℝ (Fin d) => (G z.1)⁻¹ i j) W :=
      ((hg.chart_metric hχ).smooth_inverse_entry b.toBasis i j).continuousOn.comp
        continuous_fst.continuousOn (fun _ hz => hs hz.1)
    have hv (i : Fin d) : ContinuousOn
        (fun z : E × EuclideanSpace ℝ (Fin d) => z.2 i) W :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
        continuous_snd).continuousOn
    exact (continuousOn_finsetSum Finset.univ fun i _ => (hv i).mul
      (continuousOn_finsetSum Finset.univ fun j _ => (hi i j).mul (hv j))).sqrt
  have hp (z) (hz : z ∈ W) : 0 < F z := by
    have hg' := hg.chart_gram_posDef b (MetricCoordinates.fromAtlas hχ) (hs hz.1)
    rw [MetricCoordinates.fromAtlas_form hχ g (hs hz.1)] at hg'
    have hv : z.2.ofLp ≠ 0 := by
      intro he
      have h : z.2 = 0 := PiLp.ext (fun i => congrFun he i)
      have := mem_sphere.mp hz.2
      simp [h] at this
    apply Real.sqrt_pos.mpr
    simpa only [star_trivial] using hg'.inv.dotProduct_mulVec_pos hv
  obtain ⟨c,C,hc,hC,h⟩ := positive_bounds (hk.prod (isCompact_sphere _ _)) hc hp
  refine ⟨c,C,hc,hC,fun y hy v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have he : √(v.ofLp ⬝ᵥ (G y)⁻¹ *ᵥ v.ofLp) = F (y,w) * ‖v‖ := by
    have hw' : ‖v‖ • w = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
    conv_lhs => rw [← hw']
    rw [WithLp.ofLp_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _),mul_comm]
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right (h (y,w) ⟨hy,hw⟩).1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right (h (y,w) ⟨hy,hw⟩).2 (norm_nonneg _)⟩

omit hg hχ
section Zero

local notation "Z" => EuclideanSpace ℝ (Fin 0)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Z N] [IsManifold 𝓘(ℝ,Z) ∞ N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N] [T2Space N]
    {h : BilinearField 𝓘(ℝ,Z) N}

/-- The empty Gram determinant is one. Every chart source has at most
one point, so the resulting Borel measure is counting measure. -/
theorem zero_volume (hh : IsRiemannian 𝓘(ℝ,Z) h) :
    hh.volumeMeasure (EuclideanSpace.basisFun (Fin 0) ℝ) = Measure.count := by
  let e := EuclideanSpace.basisFun (Fin 0) ℝ
  apply measure_ext_of_open_cover (fun q : N => (chartAt Z q).open_source)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x,mem_chart_source _ _⟩)
  intro q A hA hs
  rcases A.eq_empty_or_nonempty with h₀|⟨x,hx⟩
  · simp [h₀]
  let ψ := chartAt Z q
  have hψ := chart_mem_maximalAtlas (I := 𝓘(ℝ,Z)) (n := ∞) q
  have ha : A.Subsingleton := fun y hy z hz => ψ.injOn (hs hy) (hs hz) (Subsingleton.elim _ _)
  rw [hh.volumeMeasure_chart _ (MetricCoordinates.fromAtlas hψ) hA hs,ha.eq_singleton_of_mem hx,
    Measure.count_singleton]
  change (∫⁻ y in ψ '' {x}, ENNReal.ofReal ((MetricCoordinates.fromAtlas hψ).density e h y)) = 1
  simp only [MetricCoordinates.density, metricDensity, Matrix.det_isEmpty, abs_one,
    Real.sqrt_one, ENNReal.ofReal_one, setLIntegral_const, one_mul, volume_euclideanSpace_eq_dirac]
  exact Measure.dirac_apply_of_mem ⟨x,mem_singleton x,Subsingleton.elim _ _⟩

theorem finite_zero_compact (hh : IsRiemannian 𝓘(ℝ,Z) h) {K : Set N} (hk : IsCompact K) :
    K.Finite := by
  have hf := (hh.volumeMeasure_properties (EuclideanSpace.basisFun (Fin 0) ℝ)).2.1 K hk
  rw [zero_volume hh,Measure.count_apply hk.measurableSet] at hf
  exact Set.encard_ne_top_iff.mp (by simpa using hf.ne)

end Zero
end Curvature.Coarea
