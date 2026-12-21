import Curvature.Graph.SmoothMap.Overlap.Derivative
import Curvature.Graph.SmoothMap.Overlap.Strip

/-!
# Compatibility of the weak mean curvature

For `st:fd030-3:smooth-map`, all representatives agree on the
actual working overlaps. The second derivative of the spatial
transition in the weak Hessian cancels the Christoffel correction.
The comparison uses only algebraic jets at the points in question,
so the available local second-order Sobolev regularity suffices.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open WaveAtlas (Layout Selection CollarParameters)
open Weighted.Elliptic (JacobiData chart_ae operator_chart_any LocalScalar)
open Labels (read working extended patch larger label)
local notation "I" => 𝓘(ℝ,X)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B} {Z : WaveAtlas.Construction.Plan L Λ M}
    (O : WaveAtlas.Construction.Output Z P) (α : A)
    {δ : ℝ} (D : JacobiData Y)
    (he : D.endChart = Z.E.Φ) (hr : D.core.R₀ = Z.params.R)
    (hd : δ ∈ Ico (-1/2:ℝ) 0) (d : D.Member (P.metric α) (P.k α))
    (hc : Z.E.Controlled (P.g α) Z.params.Λ)

open CoefficientFormula (leading lower jetMean_eq)
open Weighted.Elliptic (operator)
local notation "op₁" => Weighted.Elliptic.Operator.first
local notation "op₂" => Weighted.Elliptic.Operator.second


theorem compatible {z : Rectangle.Domain (D.core.XSpace δ)}
    (hz : z ∈ Rectangle.openSet _ (Strip.width Z / 4)
      (radius (Strip.width Z) (FirstJets.slope Z.c.C Z.c.a)
        (Labels.constant Z.selection D hd Z.params.Λ))) :
    Labels.Compatible Z.selection (fun i =>
      (input Z.selection D he hr hd d hc i).localExpression (leading O α i) (lower O α i) z) := by
  intro i j
  let c := label Z.selection i
  let b := label Z.selection j
  let T := c.symm.trans b
  let u := D.core.reprX z.snd
  let a := input Z.selection D he hr hd d hc
  have ha := Labels.label_atlas Z.selection i
  have hb := Labels.label_atlas Z.selection j
  have hu : LocalScalar 2 u := (D.core.memX_repr z.snd).1.1
  have hh := Weighted.Elliptic.Operator.jets hu ha hb
  have hj := Weighted.Elliptic.overlap_ae ha hb
    ((ae_restrict_iff' (working Z.selection j).isOpen.measurableSet).mp
      (input_jets Z.selection D he hr hd d hc j z))
  filter_upwards [ae_restrict_mem (working Z.selection i).isOpen.measurableSet,
    input_jets Z.selection D he hr hd d hc i z,
    hj.filter_mono (ae_mono (Measure.restrict_mono_set _ (Labels.working_target Z.selection i))),
    ae_restrict_of_ae ((ae_restrict_iff' T.open_source.measurableSet).mp hh)]
      with x hx hi hj ht hy
  have h₁ := input_open Z.selection D he hr hd d hc i _ _ hz hx
  have h₂ := input_open Z.selection D he hr hd d hc j _ _ hz hy.2
  obtain ⟨hp,hq⟩ := ht ⟨Labels.working_target Z.selection i hx,hy.1⟩
  specialize hj hy.1 hy.2
  let t := z.fst + u (c.symm x)
  rw [hi.1] at h₁
  rw [hj.1,b.left_inv hy.1] at h₂
  have H : t ∈ Strip.times Z := by
    have hab : |t| < Strip.width Z / 2 := h₁.1
    exact abs_le.mp (hab.le.trans (half_le_self (Strip.positive Z).le))
  rw [Input.localExpression,Input.localExpression,hi.1,hi.2,hj.1,hj.2,b.left_inv hy.1,
    ← jetMean_eq O α i (Strip.time_flow Z H),← jetMean_eq O α j (Strip.time_flow Z H)]
  apply strip_invariant O α i j H (Labels.working_sub Z.selection i hx)
    (Labels.working_sub Z.selection j hy.2) hy.1 h₁.2.le h₂.2.le
  · intro v
    exact DFunLike.congr_fun hp v
  · intro v w
    exact DFunLike.congr_fun (DFunLike.congr_fun hq v) w

end Curvature.Graph.SmoothMap
