import Curvature.Measure.ChartDensity.Coordinates
import Curvature.Measure.ChartDensity.Overlap
import Curvature.Geometry.RicciFrames
import Mathlib.Analysis.Matrix.PosDef

/-!
# Metric weights and transition laws

Part 4, Lemma 19.22 (`st:fm021-2:chart-density`) and Part 6, Proposition 30.9
(`sc:coarea:volume`). The metric is a field on the actual tangent spaces.
Its local smooth extensions are needed only to prove continuity in the
preferred charts. C¹ coordinate changes then give continuity and the
absolute determinant law for every admissible parametrization.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature

open Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

/-- Riemannian and absolute Lorentzian volume density in orthonormal
coordinates of the Euclidean model. -/
def metricDensity (B : Form E) : ℝ := Real.sqrt |(gram B b.toBasis).det|

omit [FiniteDimensional ℝ E] in
theorem metricDensity_continuous : Continuous (metricDensity b) := by
  apply Continuous.sqrt
  apply Continuous.abs
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [gram_apply]
  fun_prop

theorem metricDensity_pos {B : Form E} (hB : B.IsInvertible) :
    0 < metricDensity b B :=
  Real.sqrt_pos.mpr (abs_pos.mpr (gram_det_ne_zero hB b.toBasis))

omit [FiniteDimensional ℝ E] in
theorem metricDensity_transition {B C : Form E} (L : E →L[ℝ] E)
    (h : ∀ u v, B u v = C (L u) (L v)) :
    metricDensity b B = metricDensity b C * |L.det| := by
  have he : B.toBilinForm = C.toBilinForm.comp L.toLinearMap L.toLinearMap := by
    ext u v
    exact h u v
  have hdet : (gram B b.toBasis).det = (gram C b.toBasis).det * L.det ^ 2 := by
    unfold gram
    rw [he, LinearMap.BilinForm.toMatrix_comp b.toBasis, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix]
    rw [ContinuousLinearMap.det]
    ring
  unfold metricDensity
  rw [hdet, abs_mul, abs_of_nonneg (sq_nonneg L.det), Real.sqrt_mul (abs_nonneg _),
    Real.sqrt_sq_eq_abs]

namespace MetricCoordinates

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {g : BilinearField I M} (X Y : MetricCoordinates I M)

/-- The coordinate density computed from the actual chart columns. -/
def density (g : BilinearField I M) (y : E) : ℝ := metricDensity b (X.form g y)

theorem density_transition (g : BilinearField I M) {y : E} (hp : X.toFun y ∈ Y.target) :
    X.density b g y = Y.density b g (Y.invFun (X.toFun y)) * |(X.transitionD Y y).det| :=
  metricDensity_transition b (X.transitionD Y y) (X.form_transition Y g hp)

theorem density_pos (hg : SmoothMetric I g) {y : E} (hy : y ∈ X.source) :
    0 < X.density b g y := metricDensity_pos b (X.form_invertible hg hy)

variable [IsManifold I 1 M]

theorem preferred_density_continuous (hg : SmoothMetric I g) (a : M) :
    ContinuousOn ((preferred I a).density b g) (extChartAt I a).target := by
  intro y hy
  obtain ⟨p, hp, rfl⟩ := (extChartAt I a).surjOn hy
  obtain ⟨G, W, hG⟩ := hg.local_extension p a hp
  have hc : ContinuousAt (fun z ↦ metricDensity b (G z)) (extChartAt I a p) :=
    (metricDensity_continuous b).continuousAt.comp
      (hG.metric.smooth.continuousOn.continuousAt (hG.metric.isOpen.mem_nhds hG.mem))
  apply hc.continuousWithinAt.congr_of_eventuallyEq_of_mem _ ((extChartAt I a).map_source hp)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hG.metric.isOpen.mem_nhds hG.mem)] with z hz hzW
  rw [density, preferred_form I g a hz, hG.agrees ⟨hz, hzW⟩]

/-- Every C¹ chart has continuous density, including at a face. -/
theorem density_continuous (hg : SmoothMetric I g) : ContinuousOn (X.density b g) X.source := by
  intro y hy
  let Y := preferred I (X.toFun y)
  let P := Y.invFun ∘ X.toFun
  let s := X.source ∩ X.toFun ⁻¹' Y.target
  have hy' : y ∈ s := ⟨hy, mem_extChartAt_source _⟩
  have hn (z) (hz : z ∈ s) : X.toFun ⁻¹' Y.target ∈ 𝓝[X.source] z :=
    (X.parametrization.continuousOn z hz.1).preimage_mem_nhdsWithin
      (Y.target_open.mem_nhds hz.2)
  have hu : UniqueDiffOn ℝ s := fun z hz ↦ (X.source_unique z hz.1).inter' (hn z hz)
  have hP : ContDiffOn ℝ 1 P s := contMDiffOn_iff_contDiffOn.mp
    (Y.coordinates.comp (X.parametrization.mono inter_subset_left) inter_subset_right)
  have hρ : ContinuousOn (Y.density b g ∘ P) s :=
    (preferred_density_continuous b hg _).comp hP.continuousOn
      (fun _ hz ↦ Y.map_target' hz.2)
  have hdet := ContinuousLinearMap.continuous_det.comp_continuousOn
    (hP.continuousOn_fderivWithin hu le_rfl)
  have he : ContinuousOn (X.density b g) s := by
    apply (hρ.mul hdet.abs).congr
    intro z hz
    rw [X.density_transition b Y g hz.2,
      ← ((X.transition_deriv Y hz.1 hz.2).mono inter_subset_left).fderivWithin (hu z hz)]
    rfl
  exact (he y hy').mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (hn _ hy'))

variable [MeasurableSpace E] [BorelSpace E]

/-- A C¹ coordinate system with the weight from the metric. -/
def weighted (hg : SmoothMetric I g) : DensityChart E M where
  toPartialEquiv := X.toPartialEquiv
  source_measurable := X.source_measurable
  target_open := X.target_open
  parametrization_cont := X.parametrization.continuousOn
  coordinates_cont := X.coordinates.continuousOn
  weight := X.density b g
  weight_cont := X.density_continuous b hg
  weight_pos := fun _ hy ↦ X.density_pos b hg hy

/-- In fact the metric transition law holds on the full overlap. -/
theorem weighted_compatible (hg : SmoothMetric I g) (B : Set M) :
    (X.weighted b hg).Compatible (Y.weighted b hg) B :=
  fun y hy hp _ ↦ ⟨X.transitionD Y y, X.transition_deriv Y hy hp, X.density_transition b Y g hp⟩

end MetricCoordinates

end Curvature
