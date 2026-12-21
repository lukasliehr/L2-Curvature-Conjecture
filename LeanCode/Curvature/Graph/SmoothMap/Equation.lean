import Curvature.Graph.SmoothMap.Field
import Curvature.Graph.Heights.Equation

/-!
# The local equations used in the moving-label argument

Use the same coefficient maps as in the smooth substitution, on
open sets containing the complete first jets of each input.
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

def equation : Heights.Equation Z.selection D hd d (U Z D hd) (F O α D he hr hd hs d hc) where
  W i := (Labels.working Z.selection i : Set X) ×ˢ Graph.Coefficients.permitted Z
  A i := Function.uncurry (leading O α i)
  B i := Function.uncurry (lower O α i)
  openSet i := (Labels.working Z.selection i).isOpen.prod (jetDomain_open _ _)
  leading i := (CoefficientFormula.working_smooth O α i).1
  lower i := (CoefficientFormula.working_smooth O α i).2
  permitted i s u hu x hx :=
    ⟨hx,(admissible Z.selection D he hr hd d hc (Strip.positive Z)
      (FirstJets.slope_pos Z.c.C_ge Z.c.a) i).permitted (Rectangle.pair s u) hu x hx⟩
  formula i _ _ hu := F_formula O α D he hr hd hs d hc hu i

end Curvature.Graph.SmoothMap
