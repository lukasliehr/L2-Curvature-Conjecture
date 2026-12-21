import Curvature.Registration.Family.Curvature.Germ

/-!
# Pulling back all ambient curvature jets through the strip

Lemma 125.14 (`st:fd188-2:caps`), Step 1. Use the same parameter
domain for the maps to the two ambient manifolds. Pull back one
metric representative to an open extension. The other metric pulls
back to that same extension on the allowed side, which suffices for
the chart transport theorem at every order.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.FamilyGeometry
open Harmonic (X)
open Temporal (Model)
open Scalar (Target)
open Chart (Form IsMetricOn curvatureJet MetricPullbackOn)
open DivCurl.Collar (pulled)
local notation "A" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,Model)

namespace Germ

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 4) M] [ChartedSpace (EuclideanHalfSpace 4) N]
    [IsManifold A ∞ M] [IsManifold A ∞ N] {g : BilinearField A M}
    {h : BilinearField A N} {hg : SmoothMetric A g} {hh : SmoothMetric A h}
    {D : Set Model} {z : Model} {f : Model → M} {f' : Model → N}

theorem compare (B : Germ hg f D z) (C : Germ hh f' D z) (hz : z ∈ D)
    (hi : Function.Injective (mfderivWithin D₄ A f D z))
    (he : ∀ w ∈ D, ∀ u v : Model,
      g (f w) (mfderivWithin D₄ A f D w u) (mfderivWithin D₄ A f D w v) =
      h (f' w) (mfderivWithin D₄ A f' D w u) (mfderivWithin D₄ A f' D w v))
    (k : ℕ) (v : Fin (4+k) → Model) :
    hg.jet k (f z) (fun i => mfderivWithin D₄ A f D z (v i)) =
      hh.jet k (f' z) (fun i => mfderivWithin D₄ A f' D z (v i)) := by
  have hdim : finrank ℝ Model = finrank ℝ Target :=
    Einstein.spacetime.toLinearEquiv.finrank_eq
  obtain ⟨e,_,hm,hU,_,P⟩ := DivCurl.Collar.local_pullback hdim B.metric.metric
    B.openSet B.smooth B.mem (B.target B.mem) (B.injective hz hi)
  let U := e.source ∩ C.U
  have ho : IsOpen U := e.open_source.inter C.openSet
  have hx : z ∈ D ∩ U := ⟨hz,hm,C.mem⟩
  have Q : MetricPullbackOn C.φ (pulled B.φ (hg.representative (f z)))
      (hh.representative (f' z)) (D ∩ U) U C.V := by
    refine ⟨P.source.mono ho inter_subset_left,C.metric.metric,C.smooth.mono inter_subset_right,
      B.unique.inter ho,inter_subset_right,fun _ hy => C.target hy.2.2,hdim,?_⟩
    intro w hw u v
    exact (B.metric_apply ⟨hw.1,hU hw.2.1⟩ u v).trans
      ((he w hw.1 u v).trans (C.metric_apply ⟨hw.1,hw.2.2⟩ u v).symm)
  exact (B.jet hz k v).symm.trans ((P.curvatureJet_map k hm v).symm.trans
    ((Q.curvatureJet_map k hx v).trans (C.jet hz k v)))

end Germ

variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ) {z : Model}

theorem product_germ (hz : z ∈ G.domain) (a : R.M) (ha : R.Y z ∈ (extChartAt A a).source) :
    Coarea.ExtendsAt ∞ G.domain z (extChartAt A a ∘ R.Y) := by
  let χ := chartAt X z.2
  have hχ : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ X := chart_mem_maximalAtlas _
  obtain ⟨C,hC⟩ := R.product.chart χ hχ z.1 (G.domain_sub hz).1 z.2
    (mem_chart_source _ _) a ha
  exact ⟨C.f,C.D,C.isOpen,hC,C.smooth,fun y hy =>
    C.agrees y.1 (G.domain_sub hy.1).1 y.2 (mem_univ _) hy.2⟩

theorem cutJet (hz : z ∈ G.domain) (k : ℕ) (v : Fin (4+k) → Model) :
    W.slab.metric.jet k (G.Φ z) (fun i => G.cutD z (v i)) =
      R.C.metric.jet k (R.Y z) (fun i => R.frame z.1 z.2 (v i)) := by
  obtain ⟨B⟩ := Germ.exists_germ W.slab.metric.toSmoothMetric hz G.unique G.smooth
    (G.germs z hz _ (mem_extChartAt_source _))
  obtain ⟨C⟩ := Germ.exists_germ R.C.metric.toSmoothMetric hz G.unique
    (R.Y_smooth.mono G.domain_sub) (G.product_germ hz _ (mem_extChartAt_source _))
  have he (w) (hw : w ∈ G.domain) (u v : Model) :
      W.metric (G.Φ w) (G.cutD w u) (G.cutD w v) =
      R.g (R.Y w) (mfderivWithin D₄ A R.Y G.domain w u)
        (mfderivWithin D₄ A R.Y G.domain w v) := by
    rw [← R.frame_eq_on G.unique G.domain_sub hw]
    exact G.isometry w hw u v
  erw [R.frame_eq_on G.unique G.domain_sub hz]
  exact B.compare C hz (G.cutD_invertible hz).injective he k v

theorem physicalJet (hz : z ∈ G.domain) (k : ℕ) (v : Fin (4+k) → Model) :
    (W.dev.space.slab.metric.rescale W.scale).jet k (G.Φ z).val
      (fun i => G.physicalD z (v i)) =
      R.C.metric.jet k (R.Y z) (fun i => R.frame z.1 z.2 (v i)) := by
  have hd : finrank ℝ Target = finrank ℝ W.E := by
    rw [W.dev.space.slab.dimension]
    simp [Target,Einstein.X,Sobolev.Domain]
  have H := W.slab.metric.toSmoothMetric.jet_map
    (W.dev.space.slab.metric.rescale W.scale).toSmoothMetric
    (W.chart.smooth.mdifferentiable (by simp)) W.chart.extensions hd (fun _ _ _ => rfl)
    k (G.Φ z) (fun i => G.cutD z (v i))
  exact H.symm.trans (G.cutJet hz k v)

end Curvature.Registration.FamilyGeometry
