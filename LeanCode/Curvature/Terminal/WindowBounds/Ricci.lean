import Curvature.Connection.Temporal.Continuity.Families
import Curvature.Coulomb.TimeRecord.SpatialPaths
import Curvature.Introduction.Size.Norm
import Curvature.Terminal.WindowBounds.Size

/-!
# Continuity of the geometric Ricci norm

Lemma `st:fd180-4:crossing-ricci`. On a compact time interval with coefficient data the function
`t ↦ ‖Ric(g(t))‖_{L²(g(t))}` is finite and continuous. In a global chart the square of the norm is
`∑ ∫ √det g G^{ij} G^{ab} R_{ia} R_{jb} dx` with `G = g⁻¹`. The components `R_{ia}` are continuous
paths in `L²(dx)`, since every term of their expansion contains a derivative of g, and the
coefficients are continuous paths of bounded fields.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.WindowBounds

open Calculus.IntrinsicPolynomials (ricciEntry ricci_expansion)
open Connection.Temporal.Continuity (path_congr path_mul path_sum)
open Coulomb.TimeRecord (bounded_path classH_path)
open Coulomb.Window (BoundedPath LpPath)
open Harmonic (X metricMatrix ricciSize volumeMeasure)
open LeafInverse (globalChart globalChart_atlas)
open MetricWeights (Comparable)
open Sobolev (axis)
open Temporal (Leaf inclusion)

local notation "S₃" => 𝓘(ℝ,X)
local notation "B" => Initial.basis
local notation "Pairs" => Fin 2 → Fin 3

/-- The integrand `√det G · G^{ij} G^{ab} R_{ia} R_{jb}` for a matrix field G. -/
def ricciDensity (G : X → Coulomb.Mat₃) (y : X) : ℝ :=
  ∑ A : Pairs, ∑ C : Pairs, √(G y).det * (∏ a, (G y)⁻¹ (A a) (C a)) *
    (ricciEntry (A 0) (A 1) G G y * ricciEntry (C 0) (C 1) G G y)

/-- The norm `(∫ √det G · G^{ij} G^{ab} R_{ia} R_{jb} dx)^{1/2}`. -/
def ricciNorm (G : X → Coulomb.Mat₃) : ℝ≥0∞ :=
  (∫⁻ y, ENNReal.ofReal (ricciDensity G y)) ^ (1/2:ℝ)

section Leaf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S₃ ∞ M]
    {γ : BilinearField S₃ M} (z : Diffeomorph S₃ S₃ M X ∞) (hγ : IsRiemannian S₃ γ)

/-- The components of the Ricci tensor in the global chart. -/
theorem ricci_components (A : Pairs) (y : X) :
    Tensor.components (Atlas.coordinateBasis (globalChart_atlas z)
        (show z.symm y ∈ (globalChart z).source from mem_univ _) B) 0 2
      (Harmonic.ricci hγ (z.symm y)) (Fin.elim0,A) =
      ricciEntry (A 0) (A 1) (metricMatrix (globalChart z) γ)
        (metricMatrix (globalChart z) γ) y := by
  have hp : z.symm y ∈ (globalChart z).source := mem_univ _
  have hy : globalChart z (z.symm y) = y := z.apply_symm_apply y
  rw [Tensor.components_eq_evaluate]
  refine (Harmonic.ricci_apply hγ _ _).trans ?_
  change hγ.ricciValue _ (Atlas.coordinateBasis (globalChart_atlas z) hp B (A 0))
    (Atlas.coordinateBasis (globalChart_atlas z) hp B (A 1)) =
      RicciCoordinates.ricci (metricMatrix (globalChart z) γ) y (A 0) (A 1)
  conv_rhs => rw [← hy]
  rw [Harmonic.ricci_inChart hγ (globalChart_atlas z) hp,
    Harmonic.metricMatrix_ricci hγ (globalChart_atlas z) ((globalChart z).map_source hp),
    Atlas.coordinateBasis_apply,Atlas.coordinateBasis_apply,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  simp [Initial.basis,Sobolev.axis]

/-- The inverse Gram matrix in the global chart. -/
theorem inverseGram_chart (y : X) :
    Initial.inverseGram hγ (Atlas.coordinateBasis (globalChart_atlas z)
        (show z.symm y ∈ (globalChart z).source from mem_univ _) B) =
      (metricMatrix (globalChart z) γ y)⁻¹ := by
  have hy : globalChart z (z.symm y) = y := z.apply_symm_apply y
  rw [Initial.inverseGram,hγ.gram_in_chart (globalChart_atlas z) (mem_univ _),hy]
  congr 1

omit [IsManifold S₃ ∞ M] in
/-- The Cartesian matrix of the metric in the labels of the global chart. -/
theorem chart_gram (γ : BilinearField S₃ M) (y : X) :
    MetricWeights.matrix (GlobalChart.metric γ z) y = metricMatrix (globalChart z) γ y := by
  ext i j
  rw [MetricWeights.matrix,Chart.gram_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
  rfl

/-- The square of the length of the Ricci tensor with the density of the volume. -/
theorem ricci_square (y : X) : √(metricMatrix (globalChart z) γ y).det *
    hγ.tensorNorm (Harmonic.ricci hγ (z.symm y)) ^ 2 =
      ricciDensity (metricMatrix (globalChart z) γ) y := by
  rw [hγ.covariant_square (Atlas.coordinateBasis (globalChart_atlas z)
    (show z.symm y ∈ (globalChart z).source from mem_univ _) B),ricciDensity,Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [ricci_components,ricci_components,inverseGram_chart]
  ring

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- The Ricci norm as an integral in the global chart. -/
theorem ricciSize_chart : ricciSize hγ univ = ricciNorm (metricMatrix (globalChart z) γ) := by
  rw [ricciNorm,← hγ.tensorL2_ricci,hγ.tensorL2_formula]
  congr 1
  have h := (GlobalChart.measurePreserving z hγ).lintegral_comp_emb
    z.toHomeomorph.measurableEmbedding
      fun y => ENNReal.ofReal (hγ.tensorNorm (Harmonic.ricci hγ (z.symm y)) ^ 2)
  refine Eq.trans (lintegral_congr fun x => ?_) (h.trans ?_)
  · rw [z.symm_apply_apply]
    rfl
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (MetricWeights.weight_continuous
    (GlobalChart.riemannian z hγ)).measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun y => ?_
  change ENNReal.ofReal (√(MetricWeights.matrix (GlobalChart.metric γ z) y).det) *
    ENNReal.ofReal _ = _
  rw [chart_gram,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),ricci_square z hγ y]

end Leaf

/-- The Ricci norm of a metric on `ℝ³` in the Cartesian components. -/
theorem ricciSize_cartesian {γ : BilinearField S₃ X} (hγ : IsRiemannian S₃ γ) :
    ricciSize hγ univ = ricciNorm (components γ) := by
  rw [ricciSize_chart (Diffeomorph.refl S₃ X ∞) hγ,metric_components]
  exact congrArg (fun g => ricciNorm (components g)) (LowReference.induced_refl γ)

/-! ### Continuity for the arrays of a window -/

namespace ArrayData

variable (i : ArrayData)

/-- The metric matrices of a window lie in a compact set of matrices of positive determinant. -/
theorem matrices_compact : ∃ S : Set Coulomb.Mat₃, IsCompact S ∧ S ⊆ {G | 0 < G.det} ∧
    ∀ t ∈ Icc i.a i.b, ∀ x, i.g t x ∈ S := by
  obtain ⟨C,-,hC⟩ := (i.paths.bounded_metric 0).uniform i.lt.le
  obtain ⟨C',-,hC'⟩ := (i.paths.bounded_inverse 0).uniform i.lt.le
  have hc : Continuous fun G : Coulomb.Mat₃ => G.det := Continuous.matrix_det continuous_id
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Coulomb.Mat₃) C').exists_bound_of_continuousOn
    hc.continuousOn
  have h₀ : (0:ℝ) < 1 + |D| := by positivity
  refine ⟨Metric.closedBall 0 C ∩ {G | (1 + |D|)⁻¹ ≤ G.det},
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hc),
    fun G hG => (inv_pos.mpr h₀).trans_le hG.2,fun t ht x => ⟨?_,?_⟩⟩
  · exact mem_closedBall_zero_iff.mpr (hC (Connection.Buffer.zero 0) t ht x)
  · have h₁ := hD _ (mem_closedBall_zero_iff.mpr (hC' (Connection.Buffer.zero 0) t ht x))
    have hp := (i.positive t ht x).det_pos
    change ‖((i.g t x)⁻¹).det‖ ≤ D at h₁
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv',Real.norm_of_nonneg (inv_pos.mpr hp).le] at h₁
    exact inv_le_of_inv_le₀ hp (h₁.trans ((le_abs_self D).trans (by linarith)))

private theorem entry_path {f : ℝ → X → Coulomb.Mat₃} (h : BoundedPath i.a i.b ⊤ 0 f)
    (j l : Fin 3) : LpPath (Icc i.a i.b) ⊤ volume fun t x => f t x j l :=
  bounded_path i.lt (h.linear (Matrix.entryLinearMap ℝ ℝ j l).toContinuousLinearMap)

/-- The integrand is a continuous path in `L¹(dx)`. -/
theorem density_path : LpPath (Icc i.a i.b) 1 volume fun t => ricciDensity (i.g t) := by
  obtain ⟨S,hS,hp,hm⟩ := i.matrices_compact
  have hf := entry_path i ((i.paths.bounded_metric 0).comp_compact hS Coulomb.det_open hp
    Coulomb.fluxMap_smooth hm)
  have hi := entry_path i (i.paths.bounded_inverse 0)
  have hR (A : Pairs) : LpPath (Icc i.a i.b) 2 volume fun t x =>
      ricciEntry (A 0) (A 1) (i.g t) (i.g t) x :=
    classH_path i.lt ((arrays.expression (Conversion.Mixed.base (ricci_expansion (A 0) (A 1)))
      le_rfl).mem i) 2 le_rfl
  have h₂ : (2:ℝ≥0∞)⁻¹ + 2⁻¹ = 1⁻¹ := by rw [ENNReal.inv_two_add_inv_two,inv_one]
  have h := path_sum Finset.univ le_rfl (fun A : Pairs => fun _ => path_sum Finset.univ le_rfl
    (fun C : Pairs => fun _ => path_mul (p₁ := ⊤) (p₂ := 1) (by simp) le_rfl
      (path_mul (p₁ := ⊤) (p₂ := ⊤) (p := ⊤) (by simp) le_top (hf (A 0) (C 0)) (hi (A 1) (C 1)))
        (path_mul h₂ le_rfl (hR A) (hR C))))
  refine path_congr h fun t _ => funext fun x => ?_
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => ?_
  rw [Fin.prod_univ_two]
  change (√(i.g t x).det * (i.g t x)⁻¹ (A 0) (C 0)) * _ * _ = _
  ring

/-- The Ricci norm of the arrays of a window is finite and continuous in time. -/
theorem ricciNorm_continuous (h₀ : ∀ t ∈ Icc i.a i.b, ∀ y, 0 ≤ ricciDensity (i.g t) y) :
    (∀ t ∈ Icc i.a i.b, ricciNorm (i.g t) < ⊤) ∧
      ContinuousOn (fun t => ricciNorm (i.g t)) (Icc i.a i.b) := by
  have h := i.density_path
  have hi (t : ℝ) (ht : t ∈ Icc i.a i.b) : Integrable (ricciDensity (i.g t)) :=
    memLp_one_iff_integrable.mp ⟨(h.borel t ht).aestronglyMeasurable,h.finite t ht⟩
  have he (t : ℝ) (ht : t ∈ Icc i.a i.b) :
      ricciNorm (i.g t) = ENNReal.ofReal (∫ y, ricciDensity (i.g t) y) ^ (1/2:ℝ) := by
    rw [ricciNorm,ofReal_integral_eq_lintegral_ofReal (hi t ht) (.of_forall (h₀ t ht))]
  refine ⟨fun t ht => ?_,ContinuousOn.congr ?_ he⟩
  · rw [he t ht]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  · refine (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).comp_continuousOn ?_
    exact fun t ht => tendsto_integral_of_L1' _ (hi t ht).aestronglyMeasurable
      (by filter_upwards [self_mem_nhdsWithin] with s hs using hi s hs) (h.continuous t ht)

end ArrayData

/-! ### The leaves of a development -/

section Development

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X} {a b l ν : ℝ}

/-- The leaf metric in the global chart of the leaf has the arrays of the window. -/
theorem CoordinateWindow.leaf_matrix (W : CoordinateWindow d x a b l ν) {s : ℝ}
    (hs : s ∈ Icc a b) : metricMatrix (globalChart (leafChart d x ⟨s,W.subset hs⟩))
      (inducedField S₃ I (inclusion J.toDomain t ⟨s,W.subset hs⟩) h) = W.arrays.g s :=
  (leaf_components (d := d) (x := x) ⟨s,W.subset hs⟩).1

variable [MeasurableSpace M] [BorelSpace M]

attribute [local instance] Temporal.Space.leaf_countable

/-- The Ricci norm of a leaf in the arrays of the window. -/
theorem CoordinateWindow.ricciSize_leaf (W : CoordinateWindow d x a b l ν) {s : ℝ}
    (hs : s ∈ Icc a b) : ricciSize (d.space.slab.slice_metric ⟨s,W.subset hs⟩) univ =
      ricciNorm (W.arrays.g s) := by
  rw [ricciSize_chart (leafChart d x ⟨s,W.subset hs⟩),W.leaf_matrix hs]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The integrand is nonnegative, since it is the squared length with the density. -/
theorem CoordinateWindow.density_nonneg (W : CoordinateWindow d x a b l ν) {s : ℝ}
    (hs : s ∈ Icc a b) (y : X) : 0 ≤ ricciDensity (W.arrays.g s) y := by
  have h := ricci_square (leafChart d x ⟨s,W.subset hs⟩)
    (d.space.slab.slice_metric ⟨s,W.subset hs⟩) y
  rw [W.leaf_matrix hs] at h
  rw [← h]
  positivity

omit [MeasurableSpace M] [BorelSpace M] in
/-- The Ricci norm of the arrays of a window is finite and continuous. -/
theorem CoordinateWindow.ricci_arrays (W : CoordinateWindow d x a b l ν) :
    (∀ s ∈ Icc a b, ricciNorm (components (LowReference.chartMetric d x s)) < ⊤) ∧
      ContinuousOn (fun s => ricciNorm (components (LowReference.chartMetric d x s))) (Icc a b) :=
  W.arrays.ricciNorm_continuous fun _ hs y => W.density_nonneg hs y

/-- **Lemma** `st:fd180-4:crossing-ricci`. On a compact interval `[a,b]` of positive length with
coefficient data the norm `‖Ric(g(s))‖_{L²(g(s))}` of the leaves is finite and continuous. -/
theorem _root_.Curvature.LowReference.CrossingCoefficients.ricci
    (H : LowReference.CrossingCoefficients d x a b l ν) :
    (∀ s : Icc a b, ricciSize (d.space.slab.slice_metric ⟨s,H.subset s.property⟩) univ < ⊤) ∧
      Continuous fun s : Icc a b =>
        ricciSize (d.space.slab.slice_metric ⟨s,H.subset s.property⟩) univ := by
  have he (s : Icc a b) := H.window.ricciSize_leaf s.property
  refine ⟨fun s => (he s).trans_lt (H.window.ricci_arrays.1 s s.property),?_⟩
  rw [funext he]
  exact H.window.ricci_arrays.2.restrict

end Development

end Curvature.Terminal.WindowBounds
