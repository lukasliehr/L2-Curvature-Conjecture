import Curvature.Graph.ExactH.Embedding
import Curvature.Graph.ExactH.Normalization
import Curvature.Graph.ExactH.Weak

/-!
# Exact mean curvature of a graph

Lemma `st:graph-a:exact-H` combines the local embedding, the signed
trace identity and the direct conormal formula. The local L³ class
is independent of the chosen Hessian representative and agrees with
the classical signed trace. The ambient metric need only satisfy the
coordinate metric conditions on the given open set. The reference
vector fixes the future orientation there.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Graph
open Sobolev (axis)

variable {G : MetricField} {Z : WaveMap} {O : Set Einstein.X} {V : Set Param}
    {Ω : Opens X} {f : X → ℝ} {A : X → Slope} {H : X → Hess}

theorem exact_mean (hG : Chart.IsMetricOn G O) (ho : IsOpen V) (hZ : ContDiffOn ℝ ∞ Z V)
    (hm : MapsTo Z V O)
    (ht : ∀ z ∈ V, G (Z z) (timeVector Z z) (timeVector Z z) < 0)
    (hf : ContDiffOn ℝ 1 f Ω) (hgraph : ∀ x ∈ Ω, (f x,x) ∈ V)
    (hpos : ∀ x ∈ Ω, (induced G Z (f x,x) (fderiv ℝ f x)).PosDef)
    (hw : WeakTwo Ω 3 f A H) :
    Green.LocalLp volume Ω 3 (weakMean G Z f H) ∧
    (∀ H', WeakTwo Ω 3 f A H' →
      weakMean G Z f H =ᵐ[volume.restrict (Ω : Set X)] weakMean G Z f H') ∧
    (ContDiffOn ℝ 2 f Ω → weakMean G Z f H =ᵐ[volume.restrict (Ω : Set X)] mean G Z f) :=
  ⟨jetMean_local hG ho hZ hm ht hf hgraph hpos hw,fun _ hw' => jetMean_congr G Z hw hw',
    fun hf' => jetMean_trace hw hf' (fun _ hx =>
      mean_eq_jetMean hG Ω.isOpen ho hZ hm ht hf' hgraph hpos hx)⟩

end Curvature.Graph
