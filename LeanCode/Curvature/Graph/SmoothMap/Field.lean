import Curvature.Graph.SmoothMap.Constants
import Curvature.Graph.SmoothMap.Overlap
import Curvature.Graph.CoefficientFormula.Joint

/-!
# The scalar mean curvature map of a collar member

Use the selected cover, width and first-jet threshold of this
collar. The map is extended by zero off the open rectangle.
Its value on each working chart is the weak expression.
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

theorem weight_mem (hd : δ ∈ Ico (-1/2:ℝ) 0) (hs : -1/2 < δ) :
    1/2-δ ∈ Ico (0:ℝ) 1 :=
  ⟨by linarith [hd.2],by linarith⟩

def charts (hd : δ ∈ Ico (-1/2:ℝ) 0) (hs : -1/2 < δ) :
    Charts Z.selection δ (Strip.width Z) (FirstJets.slope Z.c.C Z.c.a)
      (Graph.Coefficients.rowCost.{u,v} Z B (1/2-δ)) where
  time := Strip.positive Z
  slope := FirstJets.slope_pos Z.c.C_ge _
  A := leading O α
  B := lower O α
  estimates i := Graph.Coefficients.data O α i (weight_mem hd hs)
    (CoefficientFormula.working_smooth O α i).1 (CoefficientFormula.working_smooth O α i).2
    (fun _ hx => lower_zero O α i hx)

def F : Parameter D δ → d.atlas.Y δ :=
  whole Z.selection D he hr hd d hc (charts O α hd hs)

theorem smooth : ContDiffOn ℝ ∞ (F O α D he hr hd hs d hc) (U Z D hd) :=
  whole_smooth Z.selection D he hr hd d hc _

theorem zero : F O α D he hr hd hs d hc 0 = 0 :=
  whole_zero Z.selection D he hr hd d hc _

theorem F_formula {z : Parameter D δ} (hz : z ∈ U Z D hd) (i : Strip.Index Z) :
    Labels.read Z.selection i (d.atlas.yRepr δ (F O α D he hr hd hs d hc z))
      =ᵐ[(Labels.patch Z.selection i).μ]
        (input Z.selection D he hr hd d hc i).localExpression (leading O α i) (lower O α i) z :=
  whole_formula Z.selection D he hr hd d hc (charts O α hd hs) hz
    (compatible O α D he hr hd d hc hz) i

theorem fderiv_zero_ae (w : Parameter D δ) :
    d.atlas.yRepr δ (fderiv ℝ (F O α D he hr hd hs d hc) 0 w) =ᵐ[d.atlas.μ]
      fun y => w.fst * Initial.normSq (P.metric α) (P.k α) y +
        Weighted.Elliptic.operator (P.metric α) (Initial.normSq (P.metric α) (P.k α))
          (D.core.reprX w.snd) y :=
  whole_initial Z.selection D he hr hd d hc (charts O α hd hs) w _
    (fun i => linear_expression O α D he hr hd d hc i w)

theorem initial_linear (J : D.core.XSpace δ ≃L[ℝ] d.atlas.Y δ)
    (hJ : ∀ u, d.atlas.yRepr δ (J u) =ᵐ[d.atlas.μ]
      Weighted.Elliptic.operator (P.metric α) (Initial.normSq (P.metric α) (P.k α))
        (D.core.reprX u))
    (v : d.atlas.Y δ) (hv : d.atlas.yRepr δ v =ᵐ[d.atlas.μ] Initial.normSq (P.metric α) (P.k α))
    (w : Parameter D δ) :
    fderiv ℝ (F O α D he hr hd hs d hc) 0 w = w.fst • v + J w.snd := by
  refine d.atlas.y_ext δ ((fderiv_zero_ae O α D he hr hd hs d hc w).trans ?_)
  exact ((d.atlas.y_add δ _ _).trans
    (((d.atlas.y_smul δ w.fst v).trans (hv.const_smul w.fst)).add (hJ _))).symm

private theorem split_initial {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : Rectangle.Domain E → G)
    (J : E ≃L[ℝ] G) (v : G) (ht : ∀ w : Rectangle.Domain E,
      fderiv ℝ f 0 w = w.fst • v + J w.snd) :
    Rectangle.Dy f 0 0 = J.toContinuousLinearMap ∧ Rectangle.Dx f 0 0 1 = v := by
  constructor
  · apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ f 0 (Rectangle.pair 0 w) = J w
    refine (ht _).trans ?_
    change (0:ℝ) • v + J w = J w
    rw [zero_smul,zero_add]
  · change fderiv ℝ f 0 (Rectangle.pair 1 0) = v
    refine (ht _).trans ?_
    change (1:ℝ) • v + J 0 = v
    rw [one_smul,map_zero,add_zero]

theorem initial_parts (J : D.core.XSpace δ ≃L[ℝ] d.atlas.Y δ)
    (hJ : ∀ u, d.atlas.yRepr δ (J u) =ᵐ[d.atlas.μ]
      Weighted.Elliptic.operator (P.metric α) (Initial.normSq (P.metric α) (P.k α))
        (D.core.reprX u))
    (v : d.atlas.Y δ) (hv : d.atlas.yRepr δ v =ᵐ[d.atlas.μ] Initial.normSq (P.metric α) (P.k α)) :
    Rectangle.Dy (F O α D he hr hd hs d hc) 0 0 = J.toContinuousLinearMap ∧
    Rectangle.Dx (F O α D he hr hd hs d hc) 0 0 1 = v :=
  split_initial (F O α D he hr hd hs d hc) J v (initial_linear O α D he hr hd hs d hc J hJ v hv)

end Curvature.Graph.SmoothMap
