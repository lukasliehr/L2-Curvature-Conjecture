import Curvature.Registration.Family.Caps.Norms
import Curvature.Registration.Family.Leaves

/-!
# Curvature and measures of the registered caps

Lemma 125.14 (`st:fd188-2:caps`). Use the two actual cap maps into
the original physical leaves. First prove equality on every Borel
subset for every order. Only the final bound enlarges the earlier
graph image to the transported terminal patch.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.FamilyGeometry

open Harmonic (X volumeMeasure)
open Temporal (Model)
open ScalarRegion (areaWeight)
open Family
local notation "S" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)
attribute [local instance] Temporal.Space.leaf_countable

theorem graph_base_image_compact : IsCompact (G.pa '' G.graphBase) :=
  G.graph_base_compact.image_of_continuousOn
    (G.chartA.parametrization.continuousOn.mono G.graph_base_sub)

theorem graph_sq (k : ℕ) {x : X} (hx : x ∈ ball (0:X) F.RU) :
    G.graphSq k x = W.leafSq W.a k (G.pa x) :=
  G.leafSq_eq (G.pastMap.maps hx) k (G.unit x (ball_subset_ball F.outer.le hx))
    W.a _ (G.pastMap.agrees _ hx) (G.normal_a hx)

theorem terminal_sq (k : ℕ) {x : X} (hx : x ∈ ball (0:X) F.R₂) :
    R.capSq k x = W.leafSq W.b k (G.pb x) :=
  G.leafSq_eq (G.cap_mem (mem_ball_zero_iff.mp hx)) k
    (R.coordT_unit (G.domain_sub (G.cap_mem (mem_ball_zero_iff.mp hx))))
      W.b _ ((G.terminalMap le_rfl).agrees _ hx) (G.normal_b hx)

theorem density_a {x : X} (hx : x ∈ ball (0:X) F.RU) :
    areaWeight (R.coordMetric (G.graph x)) (fderiv ℝ G.h x) =
      G.chartA.density b₀ ((W.r^2)⁻¹ • W.g₀ W.a) x :=
  (Caps.density G.chartA (W.scaledLeaf W.a W.scale).spatial hx (G.form_a hx)).symm

theorem density_b {x : X} (hx : x ∈ ball (0:X) F.R₂) :
    areaWeight (R.coordMetric (0,x)) 0 =
      G.chartB.density b₀ ((W.r^2)⁻¹ • W.g₀ W.b) x :=
  (Caps.density G.chartB (W.scaledLeaf W.b W.scale).spatial hx (G.form_b hx)).symm

variable {E : Set X} (he : MeasurableSet E)

include he

theorem volume_a (hs : E ⊆ ball (0:X) F.RU) :
    (G.inducedA.restrict E).map G.pa = (W.leafVolume W.a).restrict (G.pa '' E) :=
  Caps.measure G.chartA (W.scaledLeaf W.a W.scale).spatial he hs
    (hs.trans (ball_subset_ball F.outer.le)) (fun _ hx => G.density_a (hs hx))

theorem volume_b (hs : E ⊆ ball (0:X) F.R₂) :
    (G.inducedB.restrict E).map G.pb = (W.leafVolume W.b).restrict (G.pb '' E) :=
  Caps.measure G.chartB (W.scaledLeaf W.b W.scale).spatial he hs hs
    (fun _ hx => G.density_b (hs hx))

theorem integral_a (hs : E ⊆ ball (0:X) F.RU) (k : ℕ) :
    (∫⁻ x in E, G.graphSq k x ∂G.inducedA) =
      ∫⁻ p in G.pa '' E, W.leafSq W.a k p ∂W.leafVolume W.a :=
  Caps.integral G.chartA (W.scaledLeaf W.a W.scale).spatial he hs
    (hs.trans (ball_subset_ball F.outer.le)) (fun _ hx => G.density_a (hs hx))
    (W.leafSq_measurable W.a k) (fun _ hx => G.graph_sq k (hs hx))

theorem integral_b (hs : E ⊆ ball (0:X) F.R₂) (k : ℕ) :
    (∫⁻ x in E, R.capSq k x ∂G.inducedB) =
      ∫⁻ p in G.pb '' E, W.leafSq W.b k p ∂W.leafVolume W.b :=
  Caps.integral G.chartB (W.scaledLeaf W.b W.scale).spatial he hs hs
    (fun _ hx => G.density_b (hs hx)) (W.leafSq_measurable W.b k)
      (fun _ hx => G.terminal_sq k (hs hx))

omit he

theorem caps (k : ℕ) :
    (∫⁻ x in ball (0:X) F.Rin, R.capSq k x ∂G.inducedB) =
      (∫⁻ p in G.inner, W.leafSq W.b k p ∂W.leafVolume W.b) ∧
    (∫⁻ x in G.graphBase, G.graphSq k x ∂G.inducedA) ≤
      ∫⁻ p in G.U, W.leafSq W.a k p ∂W.leafVolume W.a :=
  ⟨G.integral_b measurableSet_ball (ball_subset_ball (F.inner.trans F.R₁_lt).le) k,
    (G.integral_a G.graph_base_compact.measurableSet G.graph_base_sub k).trans_le
      (lintegral_mono_set G.graph_base_U)⟩

end Curvature.Registration.FamilyGeometry
