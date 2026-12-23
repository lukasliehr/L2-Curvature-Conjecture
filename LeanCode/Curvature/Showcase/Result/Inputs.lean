import Curvature.Showcase.Interface
import Curvature.Introduction.Development.Atlas.Fields

/-!
# The statements of the other parts of the comparison

Draft module. The theorems of this directory use the statements below as hypotheses until they are
proved in the other directories. The module is deleted when the last of them is available.
-/

open Set Filter MeasureTheory Manifold
open scoped ContDiff ENNReal Topology

noncomputable section
set_option synthInstance.maxSize 1024

universe u v w z

namespace Curvature.Showcase.Result

local notation "𝓘₃" => 𝓘(ℝ, E3)

/-- `trace_eq` of the interface. -/
def TraceEq : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S] [T2Space S]
    [SecondCountableTopology S] (g : Metric S) (h : IsRiemannian 𝓘₃ g.inner) (k : Tensor2 S)
    (x : S), trace g k x = Initial.trace h k x

/-- `InitialData.good`, `InitialData.size_eq` and `InitialData.flat_iff` of the interface. -/
structure DataInputs : Prop where
  good : ∀ D : InitialData.{u}, D.Good
  size_eq : ∀ (D : InitialData.{u}) (h : D.Good) (m : ℕ), D.size m = (D.toMaximal h).P m
  flat_iff : ∀ (D : InitialData.{u}) (h : D.Good),
    D.AsymptoticallyFlat ↔ (D.toMaximal h).AsymptoticallyFlat

/-- `exists_matching` of the interface. -/
def ExistsMatching : Prop :=
  ∀ {D : InitialData.{u}} (h : D.Good) {T : ℝ} (_ : 0 < T) (E : Development D T),
    ∃ 𝒟 : SmoothDevelopment.{u,0,0,u} (D.toMaximal h), Matches E 𝒟

/-- The statements on `Represents` of the interface. -/
structure SpacetimeInputs : Prop where
  vacuum_iff : ∀ {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] {E : Type v} {H : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {F : ℝ × S → M} [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] {h : Temporal.Space I g J t}
    {P : Temporal.Parametrization I g J t F} {T : ℝ} {n : ℝ → S → ℝ} {γ : ℝ → Metric S}
    {κ : ℝ → Tensor2 S} (_ : Represents h P T n γ κ) (_ : SmoothScalar I t) (_ : 0 < T),
    h.slab.metric.toSmoothMetric.Vacuum ↔ ∀ s ∈ Icc 0 T, ∀ x a,
      (spacetimeMetric n γ T (chartAt E3 x)).Ric (s, chartAt E3 x x) a = 0
  curvature_eq : ∀ {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] {E : Type v} {H : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {F : ℝ × S → M} [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] {h : Temporal.Space I g J t}
    {P : Temporal.Parametrization I g J t F} {T : ℝ} {n : ℝ → S → ℝ} {γ : ℝ → Metric S}
    {κ : ℝ → Tensor2 S} [MeasurableSpace S] [BorelSpace S] [MeasurableSpace M] [BorelSpace M]
    (_ : Represents h P T n γ κ) (_ : SmoothScalar I t) (_ : 0 < T) (s : J) (j : ℕ),
    (L2 (γ s) fun x =>
      let Q := spacetimeMetric n γ T (chartAt E3 x)
      let y := chartAt E3 x x
      normSq (.fromBlocks (.of fun _ _ => n s x ^ 2) 0 0 (comp (chartAt E3 x) (γ s).inner y))
        (Q.nablas Q.Riem j (s.val, y))) = h.observerSize s j
  secondForm_eq : ∀ {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] {E : Type v} {H : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {F : ℝ × S → M} [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] {h : Temporal.Space I g J t}
    {P : Temporal.Parametrization I g J t F} {T : ℝ} {n : ℝ → S → ℝ} {γ : ℝ → Metric S}
    {κ : ℝ → Tensor2 S} [MeasurableSpace S] [BorelSpace S] [MeasurableSpace M] [BorelSpace M]
    (_ : Represents h P T n γ κ) (s : J),
    L2 (γ s) (tensorSq (γ s) (κ s) · 1) = h.secondDerivativeSize s
  cauchy_iff : ∀ {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] {E : Type v} {H : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {F : ℝ × S → M} [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] {h : Temporal.Space I g J t}
    {P : Temporal.Parametrization I g J t F} {T : ℝ} {n : ℝ → S → ℝ} {γ : ℝ → Metric S}
    {κ : ℝ → Tensor2 S} (_ : Represents h P T n γ κ) (_ : 0 < T)
    (_ : I.boundary M = t ⁻¹' {0} ∪ t ⁻¹' {T}),
    (∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s) ↔
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x, CausalOn n γ x (Ioo a b) →
        (∃ p, Tendsto x (𝓝[>] a) (𝓝 p)) ∧ ∃ p, Tendsto x (𝓝[<] b) (𝓝 p)
  flat_iff : ∀ {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [T2Space S] [SecondCountableTopology S] {E : Type v} {H : Type w} {M : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {F : ℝ × S → M} [∀ s : J, ChartedSpace E3 (Temporal.Leaf J t s)]
    [∀ s : J, IsManifold 𝓘₃ ∞ (Temporal.Leaf J t s)] {h : Temporal.Space I g J t}
    {P : Temporal.Parametrization I g J t F} {T : ℝ} {n : ℝ → S → ℝ} {γ : ℝ → Metric S}
    {κ : ℝ → Tensor2 S} (_ : Represents h P T n γ κ) (_ : 0 < T),
    (∀ s ∈ Icc 0 T, ∃ ε > 0,
      FlatFamily (Icc 0 T ∩ Icc (s - ε) (s + ε)) (fun s => (γ s).inner) κ) ↔
      ∀ s : J, ∃ U : J.toInterval.Window, s ∈ U.carrier ∧
        ∃ A : h.EndAtlas U.carrier, A.WeightedContinuous

end Curvature.Showcase.Result
