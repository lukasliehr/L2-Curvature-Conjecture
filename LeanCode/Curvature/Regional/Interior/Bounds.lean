import Curvature.Regional.Interior.Chart
import Curvature.Regional.Interior.Measure
import Curvature.Regional.Interior.Absorption

/-!
# The initial energy on the retained graph base

For `st:fd188-2:interior`, express the full graph integral in the
coordinates of the earlier cap, including its boundary. Finiteness of
the two restricted curvature norms also follows directly from (R1).
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,Model)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

theorem bel_integrable :
    0 ≤ I.belRegion.initialEnergy ∧
    IntegrableOn (fun z => I.belRegion.P z (I.belRegion.T₀ z))
      I.belRegion.initial I.belRegion.initialMeasure :=
  ⟨Bel.Comparison.initial_nonneg _, (Bel.Comparison.integrable I.belRegion).1.integrableOn⟩

theorem bel_finite :
    Regional.energy I.cap.R (I.cap.R.C.metric.jetTensor 0) I.D < ⊤ ∧
    Regional.flux I.cap.B.phases (I.cap.R.C.metric.jetTensor 0) I.D < ⊤ :=
  ENNReal.add_lt_top.mp ((Regional.curvature_bound I.cap.reference I.D).trans_lt
    ENNReal.ofReal_lt_top)

theorem graph_ae : AEMeasurable I.G.graph (I.G.inducedA.restrict I.G.graphBase) := by
  have he := I.G.graph_base_compact.measurableSet
  have hs := I.G.graph_base_sub.trans (ball_subset_ball F.outer.le)
  rw [FamilyGeometry.inducedA,Caps.induced,restrict_withDensity he,
    Measure.restrict_restrict_of_subset hs]
  have hc : ContinuousOn I.G.graph I.G.graphBase :=
    I.cut.continuous_graph.mono I.G.graph_base_sub
  exact (hc.aemeasurable he).mono_ac (withDensity_absolutelyContinuous _ _)

private theorem bel_lintegral (R : Bel.Region) :
    ENNReal.ofReal R.initialEnergy = ∫⁻ z, ENNReal.ofReal (R.P z (R.T₀ z)) ∂R.initialMeasure := by
  have hi := (Bel.Comparison.integrable R).1
  have hn : 0 ≤ᵐ[R.initialMeasure] (fun z => R.P z (R.T₀ z)) :=
    (ae_restrict_mem R.initial_compact.measurableSet).mono fun z hz =>
      R.P_nonneg z hz.1.1 _ (Bel.GraphInput.graph_causal hz)
  have he : R.initialMeasure.restrict R.initial = R.initialMeasure :=
    Measure.restrict_restrict_of_subset Subset.rfl
  rw [Bel.Region.initialEnergy,he,ofReal_integral_eq_lintegral_ofReal hi hn]

theorem bel_integral :
    ENNReal.ofReal I.belRegion.initialEnergy =
      ∫⁻ x in I.G.graphBase, ENNReal.ofReal (I.belRegion.P (I.G.graph x) (I.G.T₀ x))
        ∂I.G.inducedA := by
  have hm := (Bel.Comparison.integrable I.belRegion).1.aemeasurable.ennreal_ofReal
  rw [I.bel_initialMeasure] at hm
  rw [bel_lintegral,I.bel_initialMeasure,lintegral_map' hm I.graph_ae]
  rfl

end Curvature.Registration.Family.Base
