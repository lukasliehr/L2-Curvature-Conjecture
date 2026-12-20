import Curvature.Geometry.MetricDefinitions.Core
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The Riemannian extended distance of the given metric

Start with the manuscript's bilinear field. Its smoothness construction
gives a Riemannian bundle with the same inner product. The associated
extended metric retains the original topology. It takes finite values
exactly on connected components. See `st:geometry:riemannian-distance`
and `st:fm183-1:spatial-norms`.
-/

noncomputable section

open Set Manifold Bundle
open scoped ENNReal Manifold ContDiff Topology

namespace Curvature.IsRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {g : BilinearField 𝓘(ℝ, E) M} (hg : IsRiemannian 𝓘(ℝ, E) g)

local notation "T" => (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- A bundle metric on the same tangent spaces with the given bilinear form. -/
def bundleMetric : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E T :=
  (isRiemannian_iff_bundle.mp hg).choose

theorem bundleMetric_inner : hg.bundleMetric.inner = g :=
  (isRiemannian_iff_bundle.mp hg).choose_spec

/-- Used as a local instance only, so different metrics can coexist. -/
abbrev tangentMetric : RiemannianBundle T := ⟨hg.bundleMetric.toRiemannianMetric⟩

theorem tangent_norm (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    letI : RiemannianBundle T := hg.tangentMetric
    ‖v‖ = Real.sqrt (g x v v) := by
  letI : RiemannianBundle T := hg.tangentMetric
  rw [norm_eq_sqrt_real_inner, ← hg.bundleMetric_inner]
  rfl

/-- The extended length distance on the atlas, including different components. -/
def edist (x y : M) : ℝ≥0∞ :=
  letI : RiemannianBundle T := hg.tangentMetric
  Manifold.riemannianEDist 𝓘(ℝ, E) x y

variable [T2Space M]

/-- The `EMetricSpace` has the original topology definitionally. -/
abbrev emetric : EMetricSpace M :=
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  letI : RiemannianBundle T := hg.tangentMetric
  letI : IsContinuousRiemannianBundle E T :=
    ⟨hg.bundleMetric.inner, hg.bundleMetric.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M

theorem emetric_edist (x y : M) :
    letI : EMetricSpace M := hg.emetric
    EDist.edist x y = hg.edist x y := rfl

omit [T2Space M] in
theorem edist_comm (x y : M) : hg.edist x y = hg.edist y x := by
  letI : RiemannianBundle T := hg.tangentMetric
  exact Manifold.riemannianEDist_comm (I := 𝓘(ℝ, E))

theorem isOpen_edist_lt (x : M) (r : ℝ≥0∞) :
    IsOpen {y : M | hg.edist x y < r} := by
  letI : EMetricSpace M := hg.emetric
  simp_rw [hg.edist_comm x]
  exact Metric.isOpen_eball

theorem edist_lt_top_iff (x y : M) :
    hg.edist x y < ⊤ ↔ y ∈ connectedComponent x := by
  constructor
  · intro h
    letI : RiemannianBundle T := hg.tangentMetric
    obtain ⟨γ, h0, h1, hd, _⟩ := Manifold.exists_lt_of_riemannianEDist_lt
      (I := 𝓘(ℝ, E)) (x := x) (y := y) (r := ⊤) h
    have hc := isPreconnected_Icc.image γ hd.continuousOn
    exact hc.subset_connectedComponent ⟨0, left_mem_Icc.mpr zero_le_one, h0⟩
      ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩
  · intro hy
    letI : EMetricSpace M := hg.emetric
    have ho : IsClopen (Metric.eball x ⊤) :=
      ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
    rw [hg.edist_comm]
    exact ho.connectedComponent_subset (Metric.mem_eball_self (by simp)) hy

theorem edist_eq_top_iff (x y : M) :
    hg.edist x y = ⊤ ↔ y ∉ connectedComponent x := by
  rw [← hg.edist_lt_top_iff, not_lt, top_le_iff]

include hg in
theorem component_open (x : M) : IsOpen (connectedComponent x) := by
  have he : connectedComponent x = {y | hg.edist x y < ⊤} :=
    Set.ext fun y ↦ (hg.edist_lt_top_iff x y).symm
  rw [he]
  exact hg.isOpen_edist_lt _ _

section Connected

/-- The ordinary distance is used on connected atlases only. -/
def dist [PreconnectedSpace M] (x y : M) : ℝ := (hg.edist x y).toReal

variable [PreconnectedSpace M]

/-- Apply this construction to the connected manifold with the restricted
atlas of Proposition 10.14, or directly to a connected original manifold. -/
theorem finite_edist (x y : M) : hg.edist x y ≠ ⊤ := by
  rw [Ne, hg.edist_eq_top_iff, PreconnectedSpace.connectedComponent_eq_univ]
  simp

/-- The metric has the original topology and the indicated real distance. -/
abbrev metric : MetricSpace M :=
  letI : EMetricSpace M := hg.emetric
  EMetricSpace.toMetricSpace hg.finite_edist

theorem metric_dist (x y : M) :
    letI : MetricSpace M := hg.metric
    Dist.dist x y = hg.dist x y := rfl

theorem ofReal_dist (x y : M) : ENNReal.ofReal (hg.dist x y) = hg.edist x y :=
  ENNReal.ofReal_toReal (hg.finite_edist x y)

theorem lipschitz_dist (x : M) :
    letI : MetricSpace M := hg.metric
    LipschitzWith 1 (hg.dist x) := by
  letI : MetricSpace M := hg.metric
  exact LipschitzWith.dist_right x

theorem isOpen_ball (x : M) (r : ℝ) : IsOpen {y | hg.dist x y < r} := by
  letI : MetricSpace M := hg.metric
  exact isOpen_lt (hg.lipschitz_dist x).continuous continuous_const

theorem isClosed_closedBall (x : M) (r : ℝ) : IsClosed {y | hg.dist x y ≤ r} := by
  letI : MetricSpace M := hg.metric
  exact isClosed_le (hg.lipschitz_dist x).continuous continuous_const

end Connected
end Curvature.IsRiemannian
