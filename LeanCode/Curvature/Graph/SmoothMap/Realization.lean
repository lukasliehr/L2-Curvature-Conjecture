import Curvature.Graph.SmoothMap.Field
import Curvature.Graph.SmoothMap.Weak
import Curvature.Graph.CoefficientFormula.Weak

/-!
# Geometric realization of the mixed scalar class

For `st:fd030-3:smooth-map`, all chart expressions obtained by
bounded linear selection are the actual weak mean curvature in
the ambient wave metric. The parameter adds a constant to the
height before taking this weak trace.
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

theorem weak_mean {z : Parameter D δ} (hz : z ∈ U Z D hd) (i : Strip.Index Z) :
    let f := height Z.selection D hd d i z
    let Ω := Labels.working Z.selection i
    Labels.read Z.selection i (d.atlas.yRepr δ (F O α D he hr hd hs d hc z))
      =ᵐ[Weighted.vol Ω] weakMean (Strip.metric O α i) (Strip.path O α i) f (Graph.second Ω f) := by
  intro f Ω
  have hw := weak_height Z.selection D he hr hd d hc i z
  have hj (x) (hx : x ∈ Ω) :
      f x ∈ Strip.times Z ∧ ‖fderiv ℝ f x‖ ≤ FirstJets.slope Z.c.C Z.c.a := by
    have hh := input_open Z.selection D he hr hd d hc i (Strip.width Z)
      (FirstJets.slope Z.c.C Z.c.a) hz hx
    rw [input_height Z.selection D he hr hd d hc i z x hx] at hh
    exact ⟨abs_le.mp (hh.1.le.trans (half_le_self (Strip.positive Z).le)),hh.2.le⟩
  have h := CoefficientFormula.weak_formula O α i (Labels.working_sub Z.selection i)
    (height_smooth Z.selection D hd d i z) hw.localW2 (fun x hx => (hj x hx).1)
    (fun x hx => (hj x hx).2)
  refine (F_formula O α D he hr hd hs d hc hz i).trans (EventuallyEq.trans ?_
    (h.2.2.2 hw).symm)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Input.localExpression,input_height Z.selection D he hr hd d hc i z x hx]

end Curvature.Graph.SmoothMap
