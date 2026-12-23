import Curvature.Showcase.Coordinates.Chart
import Curvature.Showcase.Coordinates.Norm
import Curvature.Showcase.Data.Metric
import Curvature.Introduction.Size.Ricci
import Curvature.Geometry.IsometricPullbacks.Regularity

/-!
# Trace, curvature and tensor norms on the three-manifold

The scalar quantities of the showcase at a point `x` are the coordinate formulas in the chart at
`x`. In every chart of the maximal atlas the local metric of the showcase has the coefficients of
the metric, and the iterated covariant derivatives of a two-tensor and of the Ricci tensor are the
chart components of `covJets` and `ricciJetTensor`. At the point `x` these are the components in
the coordinate basis, where the library has the formulas for the trace, the scalar curvature and
the norm.
-/

open Set Filter Module Manifold IsManifold
open scoped ContDiff Topology

noncomputable section

universe u

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]

/-- In a chart of the maximal atlas the local metric has the coefficients of the metric. -/
theorem inChart_expresses (g : Metric S) {φ : OpenPartialHomeomorph S E3}
    (hφ : φ ∈ maximalAtlas 𝓘₃ ∞ S) :
    (inChart φ g).Expresses Initial.basis (Atlas.coefficients φ g.inner) φ.target := by
  refine .of_subset ((isRiemannian g).toSmoothMetric.chart_metric hφ) Subset.rfl (fun i => ?_)
    fun y _ i j => comp_apply g.inner φ y i j
  simp only [inChart, Initial.basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- The components at the centre of the chart are the values on the coordinate basis. -/
theorem comp_center (k : Tensor2 S) (x : S) (i j : Fin 3) :
    comp (chartAt E3 x) k (chartAt E3 x x) i j =
      k x (Tensor.preferred Initial.basis x i) (Tensor.preferred Initial.basis x j) :=
  (comp_apply k _ _ i j).trans
    (Atlas.coefficients_apply (chart_mem_maximalAtlas x) (mem_chart_source E3 x) k _ _)

section Derivative

variable {g : Metric S} (h : IsRiemannian 𝓘₃ g.inner) {φ : OpenPartialHomeomorph S E3} {q : ℕ}

/-- The coordinate formula for the covariant derivative of a smooth covariant tensor field. -/
theorem nabla_inChart (hφ : φ ∈ maximalAtlas 𝓘₃ ∞ S) {F : Tensor.Field E3 S 0 q}
    (hF : Tensor.RegularOn Initial.basis ∞ F univ) {T : E3 → (Fin q → Fin 3) → ℝ}
    (hT : ∀ y ∈ φ.target, ∀ a, T y a = Tensor.inChart Initial.basis φ F Fin.elim0 a y)
    {y : E3} (hy : y ∈ φ.target) (a : Fin (q + 1) → Fin 3) :
    (inChart φ g).nabla T y a = Tensor.inChart Initial.basis φ
      (Tensor.covariantDerivative Initial.basis h.toSmoothMetric F) Fin.elim0 a y := by
  have H := inChart_expresses g hφ
  have hd := (hF φ hφ Fin.elim0 (Fin.tail a)).contDiffAt
    ((φ.isOpen_inter_preimage_symm isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)
  obtain ⟨p, hp, rfl⟩ := φ.surjOn hy
  rw [Tensor.covariantDerivative_inChart h.toSmoothMetric hφ hp isOpen_univ (mem_univ p) hF,
    Tensor.covarAt_apply, LocalMetric.nabla,
    H.d_congr ⟨hy, hy⟩ (fun z hz => hT z hz.1 _) (hd.differentiableAt (by simp))]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun m _ => ?_)
  rw [H.Γ_eq ⟨hy, hy⟩, hT _ hy, Basis.dualBasis_apply]
  rfl

/-- All covariant derivatives of a smooth two-tensor in a chart. -/
theorem nablas_covJets (hφ : φ ∈ maximalAtlas 𝓘₃ ∞ S) {F : Tensor.Field E3 S 0 q}
    (hF : Coarea.RegularTensor 𝓘₃ Initial.basis ∞ F) {T : E3 → (Fin q → Fin 3) → ℝ}
    (hT : ∀ y ∈ φ.target, ∀ a, T y a = Tensor.inChart Initial.basis φ F Fin.elim0 a y) (j : ℕ) :
    ∀ y ∈ φ.target, ∀ a, (inChart φ g).nablas T j y a =
      Tensor.inChart Initial.basis φ (h.covJets hF j) Fin.elim0 a y := by
  induction j with
  | zero => exact hT
  | succ j ih =>
    intro y hy a
    rw [h.covJets_succ hF j]
    exact nabla_inChart h hφ
      (IsometricPullback.regular_of_coarea Initial.basis (h.covJets_regular hF j)) ih hy a

end Derivative

variable (g : Metric S) (h : IsRiemannian 𝓘₃ g.inner) (k : Tensor2 S)

theorem compAt_inChart (x : S) : ∀ y ∈ (chartAt E3 x).target, ∀ a, compAt k x y a =
    Tensor.inChart Initial.basis (chartAt E3 x) (Tensor.ofFormField k) Fin.elim0 a y :=
  fun y hy a => (comp_apply k _ y _ _).trans
    (Tensor.inChart_ofFormField Initial.basis (chart_mem_maximalAtlas x) k Fin.elim0 a hy).symm

/-- The squared length of the showcase of the components of a covariant tensor at `x`. -/
theorem normSq_center (x : S) {q : ℕ} (F : Tensor.Field E3 S 0 q) :
    normSq ((inChart (chartAt E3 x) g).g (chartAt E3 x x))
      (fun a => Tensor.inChart Initial.basis (chartAt E3 x) F Fin.elim0 a (chartAt E3 x x)) =
      h.tensorNorm (F x) ^ 2 := by
  simp only [Tensor.inChart_apply Initial.basis (chart_mem_maximalAtlas x) (mem_chart_source E3 x)]
  exact normSq_eq_tensorNorm h (Tensor.preferred Initial.basis x) (comp_center g.inner x) (F x)

theorem tensorSq_eq (hk : Coarea.RegularTensor 𝓘₃ Initial.basis ∞ (Tensor.ofFormField k)) (x : S)
    (j : ℕ) : tensorSq g k x j = h.tensorNorm (h.covJets hk j x) ^ 2 := by
  rw [← normSq_center g h x]
  exact congrArg (normSq ((inChart (chartAt E3 x) g).g (chartAt E3 x x))) (funext fun a =>
    nablas_covJets h (chart_mem_maximalAtlas x) hk (compAt_inChart k x) j _
      (mem_chart_target E3 x) a)

theorem ricciSq_eq (x : S) (j : ℕ) :
    ricciSq g x j = h.tensorNorm (h.ricciJetTensor j x) ^ 2 := by
  rw [← normSq_center g h x]
  exact congrArg (normSq ((inChart (chartAt E3 x) g).g (chartAt E3 x x))) (funext fun a =>
    ((inChart_expresses g (chart_mem_maximalAtlas x)).nablas_Ric
      ⟨mem_chart_target E3 x, mem_chart_target E3 x⟩ j a).trans
    (h.toSmoothMetric.ricciJetTensor_preferred Initial.basis x j Fin.elim0 a
      (mem_chart_target E3 x)).symm)

/-- The inverse matrix of the metric at the centre of the chart. -/
theorem inverse_center (x : S) : ((inChart (chartAt E3 x) g).g (chartAt E3 x x))⁻¹ =
    Initial.inverseGram h (Tensor.preferred Initial.basis x) :=
  congrArg _ (Matrix.ext (comp_center g.inner x))

theorem trace_eq (x : S) : trace g k x = Initial.trace h k x := by
  rw [Initial.trace_components h k (Tensor.preferred Initial.basis x), trace, LocalMetric.tr,
    inverse_center g h x]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg _ (comp_center k x i j)

/-- The scalar curvature is the trace of the Ricci tensor. -/
theorem scalar_eq (x : S) : scalar g x = h.scalar x := by
  let φ := chartAt E3 x
  have hφ : φ ∈ maximalAtlas 𝓘₃ ∞ S := chart_mem_maximalAtlas x
  have hx : φ x ∈ φ.target := mem_chart_target E3 x
  have H := inChart_expresses g hφ
  have hR : MetricRepresentative 𝓘₃ g.inner x x (Atlas.coefficients φ g.inner) φ.target :=
    ⟨mem_extChartAt_source x, hx, H.metric,
      fun _ hy => (chartMetric_eq_coefficients g.inner x hy.2).symm⟩
  rw [h.toSmoothMetric.scalar_eq (chartExtensions_of_smooth contMDiff_id) hR]
  refine Eq.trans ?_ (H.metric.scalar_eq_sum hx Initial.basis).symm
  rw [scalar, LocalMetric.tr, H.gram_eq ⟨hx, hx⟩]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg _ (H.Ric_eq ⟨hx, hx⟩ _)

end Curvature.Showcase
