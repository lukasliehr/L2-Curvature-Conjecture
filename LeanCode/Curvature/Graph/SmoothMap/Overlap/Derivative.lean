import Curvature.Graph.SmoothMap.Overlap.Linear
import Curvature.Graph.SmoothMap.Overlap.Jets

/-!
# The local differential as the initial weak scalar operator

The direction need not have smooth second derivatives. Identify
both weak slots on the same full-measure set in the working patch.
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


theorem linear_expression (i : Strip.Index Z) (z : Rectangle.Domain (D.core.XSpace δ)) :
    (input Z.selection D he hr hd d hc i).linearExpression (leading O α i) (lower O α i) z
      =ᵐ[(patch Z.selection i).μ]
        (fun y => z.fst * Initial.normSq (P.metric α) (P.k α) y +
          operator (P.metric α) (Initial.normSq (P.metric α) (P.k α)) (D.core.reprX z.snd) y) ∘
          (label Z.selection i).symm := by
  let c := label Z.selection i
  let u := D.core.reprX z.snd
  let V := Initial.normSq (P.metric α) (P.k α)
  have hu : LocalScalar 2 u := (D.core.memX_repr z.snd).1.1
  have hop := operator_chart_any (P.metric α) (V := V) hu c (Labels.label_atlas Z.selection i)
  filter_upwards [ae_restrict_mem (working Z.selection i).isOpen.measurableSet,
    input_jets Z.selection D he hr hd d hc i z,
    hop.filter_mono (ae_mono (Measure.restrict_mono_set _ (Labels.working_target Z.selection i)))]
    with x hx hj hJ
  rw [Input.linearExpression,pointwise_linear O α i hx,hj.1,hj.2]
  change Jacobi.linear (Harmonic.metricMatrix c (P.g α)) x (V (c.symm x))
      (z.fst + u (c.symm x)) (op₁ c u x) (op₂ c u x) =
    z.fst * V (c.symm x) + (operator (P.metric α) V u ∘ c.symm) x
  rw [hJ,Jacobi.linear,Weighted.Elliptic.Operator.localJ,Weighted.Geometric.operator]
  have hl : Weighted.Geometric.laplace (Weighted.Elliptic.target c)
      (Harmonic.metricMatrix c (P.g α)) (u ∘ c.symm) x = ∑ i, ∑ j,
        (Harmonic.metricMatrix c (P.g α) x)⁻¹ i j *
          (op₂ c u x (Sobolev.axis i) (Sobolev.axis j) -
            ∑ l, RicciCoordinates.Γ (Harmonic.metricMatrix c (P.g α)) l i j x *
              op₁ c u x (Sobolev.axis l)) := by
    simp only [Weighted.Elliptic.Operator.first,Weighted.Elliptic.Operator.second,
      Graph.first_axis,Graph.second_axis]
    rfl
  rw [hl,Function.comp_apply,Function.comp_apply]
  ring

end Curvature.Graph.SmoothMap
