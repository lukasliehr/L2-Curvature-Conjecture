import Curvature.Graph.SmoothMap.Equation
import Curvature.Graph.SmoothMap.Realization
import Curvature.Graph.SmoothMap.Depth

/-!
# Smooth weak mean curvature in the weaker rectangle

Lemma `st:fd030-3:smooth-map`. The jets are those of the weak
height in the working labels. Both derivative estimates are in
operator norm for the sum norm on the parameter space. The constants
are common across the family and depend on only finitely many caps.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open WaveAtlas (Layout)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open CoefficientFormula (leading lower)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type u} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : A)
    {δ : ℝ} (D : JacobiData Y)
    (he : D.endChart = Z.E.Φ) (hr : D.core.R₀ = Z.params.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (hs : -1/2 < δ) (d : D.Member (P.metric α) (P.k α))
    (hc : Z.E.Controlled (P.g α) Z.params.Λ)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

theorem fderiv_bound {z : Parameter D δ} (hz : z ∈ U Z D hd) :
    ‖fderiv ℝ (F O α D he hr hd hs d hc) z‖ ≤ M₁.{u,v} Z B D hd :=
  whole_bound Z.selection D he hr hd d hc (charts O α hd hs) hz

theorem fderiv_lipschitz {z w : Parameter D δ} (hz : z ∈ U Z D hd) (hw : w ∈ U Z D hd) :
    ‖fderiv ℝ (F O α D he hr hd hs d hc) z - fderiv ℝ (F O α D he hr hd hs d hc) w‖ ≤
      M₂.{u,v} Z B D hd * ‖z-w‖ :=
  whole_lipschitz Z.selection D he hr hd d hc (charts O α hd hs) hz hw

end Curvature.Graph.SmoothMap
