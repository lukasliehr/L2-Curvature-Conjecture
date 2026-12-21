import Curvature.Restart.NormalBounds.Compact
import Curvature.ClassicalLapse.Continuation

/-!
# Choosing the compact prefix

No metric estimate is required at the terminal time. For each
earlier time use the midpoint to obtain a compact initial segment.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Development
open Harmonic (X metricMatrix volumeMeasure)
open Temporal (Leaf)
open ClassicalLapse (Ω Atlas Family EndData InitialCharts arrayConstant tensorSize)
open Extension.Classical (Wnorm MemW classicalPartial MatArray)
open Weighted (JetIndex vol Index exterior)
open Sobolev (classicalGradient)
open Restart.NormalBounds (ChartBound U)

local notation "S" => 𝓘(ℝ,X)
universe u
variable {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth) {H : EndData D} (C : InitialCharts H)
    {b b' κ r : ℝ} {A : ℕ → ℝ}
    (hb : 0 < b) (hJ : Ico 0 b ⊆ J.carrier) (hbb : b ≤ b')
    (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → tensorSize (d.product.riemannian d.space s) ⊤
      (Tensor.ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.labelledDatum s).P j ≤ ENNReal.ofReal (A j))
open Restart.NormalBounds (chart_bound U_nonneg L)

include hd C hb hJ hbb hκ hA hk hp

theorem normal_chart (hr : r ∈ Ico 0 b) :
    ChartBound C.A (d.product.metric r) (d.product.second d.space r) (d.labelLapse r) (U C b' κ A) ∧
    ∀ i, Green.Comparison (d.product.metric r) (C.A.chart i) (C.A.chart i).source (L C b' κ) := by
  let s := (r+b)/2
  have hs : 0 < s := by unfold s; linarith [hr.1]
  have hsb : s < b := by unfold s; linarith [hr.2]
  have hrs : r ∈ Icc 0 s := ⟨hr.1,by unfold s; linarith [hr.2]⟩
  have hsb' := hsb.le.trans hbb
  obtain ⟨P,hg,hk',hn,hc,hS,hK,hQ⟩ :=
    d.prefix_family hd C hb hJ hκ hA hk hp hs hsb
  rw [← hg,← hk',← hn]
  exact Restart.NormalBounds.compact C P ((congrFun hg 0).trans d.initial_metric)
    hc hS hK hQ hA hbb hsb' hrs

end Curvature.Development
