import Curvature.Geometry.Distance
import Curvature.Geometry.MetricDefinitions.SpatialMeasure
import Curvature.Measure.ChartDensity
import Curvature.Measure.MaskBackground
import Curvature.Calculus.FiniteSchwarz
import Curvature.Angular.Segment
import Curvature.Einstein.IntegralNorms
import Curvature.Heat.Background.Integration
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Background results for registered windows

Remark 125.3 (`st:a2-registered-family:background`).

* Item (1) uses `IsRiemannian.chart_density`, `induced_density`,
  `SmoothMetric.volumeMeasure_chart` and `SmoothMetric.submanifold_pushforward`.
  The latter includes the empty submanifold. For arbitrary nondegenerate
  induced metrics the chart weight is `metricDensity`, with absolute determinant.
* For (3), `Heat.Background.tonelli` needs s-finiteness of the inner
  measure alone. Use `Wave.product_integrals` for Bochner integration,
  `Heat.Background.countable`, `Wave.increasing_integral` and
  `Wave.dominated_integral_seq` for limits, and `Angular.segment_integral`
  for the segment formula. Use `Wave.finite_measure_decomposition` for
  σ-finite measures.
* For (4), the connected component is `componentDomain`. On this
  manifold use `IsRiemannian.dist_eq_iInf_length`, `metric_topology`,
  `dist_lipschitz`, `cutSpeed_zero` and `length_eq`.
* Item (6) is `Einstein.restricted_norms`, including zero mass. Item
  (8) uses `MaskBackground.volume_sections` for a restricted smooth
  volume and `MaskBackground.sections` for Euclidean frequencies.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology Real

namespace Curvature.Registration.FamilyBackground

theorem finite_decomposition {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] :
    ∃ m : ℕ → Measure X, (∀ n, IsFiniteMeasure (m n)) ∧ μ = Measure.sum m :=
  SFinite.out'

/-- The factor remains correct for an empty array. -/
theorem sum_bound {m : ℕ} (a : Fin m → ℝ) :
    (∑ i, a i) ≤ √(m:ℝ) * √(∑ i, a i ^ 2) := by
  simpa using (le_abs_self _).trans (array_cauchy (fun _ => 1) a)

theorem dense_tests (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    ∃ S : Set X, S.Countable ∧ Dense S ∧ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x ∈ S, x ∈ U := by
  obtain ⟨S,hc,hd⟩ := TopologicalSpace.exists_countable_dense X
  exact ⟨S,hc,hd,fun _ => hd.exists_mem_open⟩

theorem change_at_cuts {s : Set ℝ} (hs : s.Finite) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, t ∉ s → f t = g t) :
    (∫ t in Icc (0:ℝ) 1, f t) = ∫ t in Icc (0:ℝ) 1, g t := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ∉ s by simpa [ae_iff] using hs.measure_zero volume)] with t ht ht'
  exact h t ht ht'

section Differential
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem closed_ball_bound {p x y : E} {r L : ℝ} {w : E → F}
    (hd : ∀ z ∈ closedBall p r, DifferentiableAt ℝ w z)
    (hb : ∀ z ∈ closedBall p r, ‖fderiv ℝ w z‖ ≤ L)
    (hx : x ∈ closedBall p r) (hy : y ∈ closedBall p r) :
    ‖w y - w x‖ ≤ L * ‖y - x‖ :=
  (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le hd hb hx hy

theorem extend_zero {U : Set E} (ho : IsOpen U) {w : E → F} (hw : ContDiffOn ℝ 1 w U)
    {x : E} (hx : x ∈ U) :
    U.indicator w =ᶠ[𝓝 x] w ∧ HasFDerivAt (U.indicator w) (fderiv ℝ w x) x := by
  have he : U.indicator w =ᶠ[𝓝 x] w :=
    (ho.eventually_mem hx).mono fun _ hy => indicator_of_mem hy _
  exact ⟨he,((hw.contDiffAt (ho.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
    |>.congr_of_eventuallyEq he⟩

theorem critical {f : E → ℝ} {x : E} {L : E →L[ℝ] ℝ}
    (he : IsLocalExtr f x) (hd : HasFDerivAt f L x) : L = 0 :=
  he.hasFDerivAt_eq_zero hd

theorem critical_on {f w : E → ℝ} {x : E} {L : E →L[ℝ] ℝ} {U : Set E}
    (ho : IsOpen U) (hx : x ∈ U) (he : IsLocalExtrOn f U x)
    (hd : HasFDerivWithinAt f L U x) (hw : EqOn w f U) :
    IsLocalExtr w x ∧ HasFDerivAt w L x ∧ L = 0 := by
  have H := ho.mem_nhds hx
  have e := hw.eventuallyEq_of_mem H
  have h := he.isLocalExtr H
  exact ⟨h.congr e.symm,(hd.hasFDerivAt H).congr_of_eventuallyEq e,
    critical h (hd.hasFDerivAt H)⟩

end Differential

theorem compact_bounds {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {f : X → ℝ} (hf : ContinuousOn f K) : BddAbove (f '' K) ∧ BddBelow (f '' K) :=
  ⟨hk.bddAbove_image hf,hk.bddBelow_image hf⟩

theorem sphere_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (w : E → ℝ≥0∞) (x : E) (r : ℝ) :
    μ (sphere x r) = 0 ∧ μ.withDensity w (sphere x r) = 0 := by
  have h := Measure.addHaar_sphere μ x r
  exact ⟨h,withDensity_absolutelyContinuous _ _ h⟩

end Curvature.Registration.FamilyBackground
