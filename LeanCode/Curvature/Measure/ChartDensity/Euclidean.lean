import Curvature.Measure.ChartDensity.Volume
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Coordinate normalization and positive densities

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`), and Part 6, Proposition
30.9 (`sc:coarea:volume`), part (iv). Orthogonal basis choices do not
affect the metric density. The constant Euclidean metric returns exactly
Lebesgue measure. Positive definite forms need no absolute value.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Manifold RealInnerProductSpace Matrix

noncomputable section

namespace Curvature

open Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis ι ℝ E)

theorem metricDensity_of_positive {B : Form E} (hs : ∀ u v, B u v = B v u)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    metricDensity b B = Real.sqrt (gram B b.toBasis).det := by
  have h : (gram B b.toBasis).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, gram_apply]
      exact hs _ _
    · intro x hx
      rw [star_trivial, gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      exact hp _ (by simpa)
  exact congrArg Real.sqrt (abs_of_pos h.det_pos)

private theorem gram_det_of_operator (B : Form E) (L : E →ₗ[ℝ] E)
    (h : ∀ x y, ⟪L x, y⟫ = B x y) : (gram B b.toBasis).det = LinearMap.det L := by
  have hm : gram B b.toBasis = (LinearMap.toMatrix b.toBasis b.toBasis L)ᵀ := by
    ext i j
    rw [gram_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
      b.repr_apply_apply, OrthonormalBasis.coe_toBasis, real_inner_comm, h]
  rw [hm, Matrix.det_transpose, LinearMap.det_toMatrix]

theorem metricDensity_basis [FiniteDimensional ℝ E]
    (c : OrthonormalBasis κ ℝ E) (B : Form E) : metricDensity b B = metricDensity c B := by
  letI := FiniteDimensional.complete ℝ E
  let L : E →ₗ[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearEquiv.toLinearMap.comp B.toLinearMap
  have h (x y : E) : ⟪L x, y⟫ = B x y := InnerProductSpace.toDual_symm_apply
  rw [metricDensity, metricDensity, gram_det_of_operator b B L h, gram_det_of_operator c B L h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem SmoothMetric.volumeMeasure_basis {H M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : SmoothMetric I g) (c : OrthonormalBasis κ ℝ E) :
    hg.volumeMeasure b = hg.volumeMeasure c := by
  apply DensityChart.unique_measure (hg.preferred_cover b) (hg.volumeMeasure_preferred b)
  intro a
  rw [show (hg.preferredChart b a).target = (hg.preferredChart c a).target from rfl,
    hg.volumeMeasure_preferred]
  ext A hA
  rw [DensityChart.localMeasure_apply _ hA, DensityChart.localMeasure_apply _ hA]
  exact lintegral_congr fun _ ↦ congrArg ENNReal.ofReal (metricDensity_basis c b _)

/-- The Euclidean metric as a field on the actual tangent spaces. -/
def euclideanField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    BilinearField 𝓘(ℝ, E) E := fun _ ↦ (innerSL ℝ : Form E)

omit [MeasurableSpace E] [BorelSpace E] in
theorem euclidean_chartMetric (a y u v : E) :
    chartMetric 𝓘(ℝ, E) (euclideanField E) a y u v = ⟪u, v⟫ := by
  have he (p : E) : chartD 𝓘(ℝ, E) a p = ContinuousLinearMap.id ℝ E := by
    rw [chartD, extChartAt_model_space_eq_id]
    exact mfderiv_id
  rw [chartMetric_apply]
  simp only [he]
  change ⟪(ContinuousLinearMap.id ℝ E).inverse u, (ContinuousLinearMap.id ℝ E).inverse v⟫ = _
  rw [ContinuousLinearMap.inverse_id]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem euclideanField_smooth : SmoothMetric 𝓘(ℝ, E) (euclideanField E) where
  symm _ u v := by
    have hs (x y : E) : ⟪x, y⟫ = ⟪y, x⟫ := by rw [real_inner_comm]
    exact hs u v
  nondegenerate p := by
    have hi : Function.Injective (innerSL ℝ : Form E) := by
      intro u v h
      apply ext_inner_right ℝ
      exact fun w ↦ DFunLike.congr_fun h w
    exact hi
  entries p a _ i j := by
    refine ⟨univ, fun _ ↦ ⟪finBasis ℝ E i, finBasis ℝ E j⟫,
      isOpen_univ, mem_univ _, contDiffOn_const, ?_⟩
    exact fun y _ ↦ (euclidean_chartMetric a y _ _).symm

/-- In a Euclidean model the metric measure is exactly the Borel volume. -/
theorem euclidean_volumeMeasure :
    (euclideanField_smooth (E := E)).volumeMeasure b = volume := by
  let hg := euclideanField_smooth (E := E)
  let X := hg.preferredChart b 0
  have hX : X.target = univ := by
    change (extChartAt 𝓘(ℝ, E) (0 : E)).source = univ
    rw [extChartAt_model_space_eq_id]
    rfl
  have hw (y) : X.weight y = 1 := by
    change metricDensity b ((MetricCoordinates.preferred 𝓘(ℝ, E) 0).form (euclideanField E) y) = 1
    rw [MetricCoordinates.preferred_form _ _ _ (by rw [extChartAt_model_space_eq_id]; trivial)]
    have hm : gram (chartMetric 𝓘(ℝ, E) (euclideanField E) 0 y) b.toBasis = 1 := by
      ext i j
      rw [gram_apply, euclidean_chartMetric, OrthonormalBasis.coe_toBasis, Matrix.one_apply]
      exact orthonormal_iff_ite.mp b.orthonormal _ _
    simp [metricDensity, hm]
  ext A hA
  have hμ : (hg.volumeMeasure b).restrict X.target = X.localMeasure :=
    hg.volumeMeasure_preferred b 0
  have hs : A ⊆ X.target := by rw [hX]; exact subset_univ _
  have hx : X.invFun = id := by
    change ⇑(extChartAt 𝓘(ℝ, E) (0 : E)) = id
    rw [extChartAt_model_space_eq_id]
    rfl
  rw [DensityChart.measure_chart hμ hA hs, hx, image_id]
  simp [hw]

end Curvature
