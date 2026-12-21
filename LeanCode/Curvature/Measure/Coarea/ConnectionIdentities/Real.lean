import Curvature.Measure.Coarea.ConnectionIdentities.Field

/-!
# Real metric compatibility on every mixed tensor bundle

Part of st:coarea:connection-identities. Both representative arrays
are differentiable in the same ambient chart, even at a face. Their
contraction gives a representative of the scalar field near the point.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea.Connection
open Tensor Chart Cap

variable {E M H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] {g : BilinearField I M}
    [Fintype ι] [DecidableEq ι] {r s : ℕ} {a p : M}
    {F G : Ambient I M r s} {b : Basis ι ℝ E}
    {A B : E → Entries ι r s}
    (ha : HasChartExtensions I I (id : M → M)) (hg : SmoothMetric I g)

theorem pairing_components {D : E → Form E} {U : Set E}
    (R : MetricRepresentative I g a p D U)
    {Y Z : Tensor (TangentSpace I p) r s} {S T : Entries ι r s}
    (hb : p ∈ (chartAt H a).source)
    (hS : ∀ i j, S i j = components (frame ha a hb b) r s Y (i,j))
    (hT : ∀ i j, T i j = components (frame ha a hb b) r s Z (i,j)) :
    metricPair (hg.flat p) r s Y Z = contractPair (gram (D (extChartAt I a p)) b) S T := by
  let c := frame ha a hb b
  have he : Matrix.of (fun i j => hg.flat p (c i) (c j)) = gram (D (extChartAt I a p)) b := by
    ext i j
    have hc (i) : chartD I a p (c i) = b i := (Cap.preferred ha a).D_basis ha hb b i
    rw [Matrix.of_apply, gram_apply, hg.flat_apply, ← R.eval R.source R.mem, hc, hc]
  rw [metricPair_components c _ (hg.symm p)]
  simp only [he, contractPair, hS, hT, Prod.mk.eta, c]

theorem pairing_germ (hA : Represents ha b F p p A) (hB : Represents ha b G p p B) :
    (fun q => metricPair (hg.flat q) r s (F q) (G q)) =ᶠ[𝓝 p]
      (fun y => contractPair (gram (hg.representative p y) b) (A y) (B y)) ∘ (extChartAt I p) := by
  obtain ⟨U,R⟩ := hg.representative_spec p
  let c := extChartAt I p
  have ht : Tendsto c (𝓝 p) (𝓝[c.target] (c p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_extChartAt' R.source).tendsto,
      Filter.mem_of_superset (extChartAt_source_mem_nhds' R.source) (fun _ hy => c.map_source hy)⟩
  filter_upwards [extChartAt_source_mem_nhds' R.source,
    (continuousAt_extChartAt' R.source).preimage_mem_nhds (R.metric.isOpen.mem_nhds R.mem),
    ht.eventually hA.2, ht.eventually hB.2] with q hq hu he hf
  have hq' : q ∈ (chartAt H p).source := by rwa [← extChartAt_source I]
  rw [Function.comp_apply, he, hf]
  exact pairing_components ha hg (show MetricRepresentative I g p q (hg.representative p) U from
    ⟨hq, hu, R.metric, R.agrees⟩) hq'
      (entries_apply b F _ ha hq') (entries_apply b G _ ha hq')

theorem pairing_jet (hF : RegularTensor I b 1 F) (hG : RegularTensor I b 1 G) (p : M) :
    let f := fun q => metricPair (hg.flat q) r s (F q) (G q)
    MDifferentiableAt I 𝓘(ℝ,ℝ) f p ∧ ∀ v : TangentSpace I p, mvfderiv I f p v =
      metricPair (hg.flat p) r s (cov ha hg b F p v) (G p) +
      metricPair (hg.flat p) r s (F p) (cov ha hg b G p v) := by
  intro f
  obtain ⟨A,hA⟩ := represents ha hF (mem_extChartAt_source p)
  obtain ⟨B,hB⟩ := represents ha hG (mem_extChartAt_source p)
  obtain ⟨U,R⟩ := hg.representative_spec p
  have hd := pair_diff b R.metric R.mem hA.1 hB.1
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source H p)
  have he := pairing_germ ha hg hA hB
  refine ⟨(hd.mdifferentiableAt.comp p hc).congr_of_eventuallyEq he, fun v => ?_⟩
  have hm := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  rw [mfderiv_comp _ hd.mdifferentiableAt hc, mfderiv_eq_fderiv] at hm
  refine (DFunLike.congr_fun hm v).trans ?_
  have h₁ := pairing_components ha hg R (mem_chart_source H p)
    (fun i j => (cov_components ha hg hA v i j).symm) (values ha hB (mem_chart_source H p))
  have h₂ := pairing_components ha hg R (mem_chart_source H p)
    (values ha hA (mem_chart_source H p)) (fun i j => (cov_components ha hg hB v i j).symm)
  exact (pair_deriv b R.metric R.mem hA.1 hB.1 (chartD I p p v)).trans
    (congrArg₂ (· + ·) h₁.symm h₂.symm)

end Curvature.Coarea.Connection
