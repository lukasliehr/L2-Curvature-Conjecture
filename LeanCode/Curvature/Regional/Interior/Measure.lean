import Curvature.Regional.Interior.Region
import Curvature.Registration.Family.Caps.Norms

/-!
# The same cap measure for balance and jet transport

For `st:fd188-2:interior`, the compact portion of the earlier
spacelike cap retains the density computed in the entire graph
manifold. It is the pushforward of the exact parameter measure
from `st:fd188-2:caps`, restricted to its closed graph base.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional.GraphAtlas

open Harmonic (X volumeMeasure)
open Registration.Family
open ScalarRegion (CutData)
local notation "b₃" => (EuclideanSpace.basisFun (Fin 3) ℝ)
local notation "S" => 𝓘(ℝ,X)

variable (C : CutData)

attribute [local instance] charts manifold

abbrev coordinates : MetricCoordinates S C.Γ := MetricCoordinates.fromAtlas (atlas C)

theorem graph_density {x : X} (hx : x ∈ C.B) :
    (coordinates C).density b₃ (metric C) x = C.graphDensity x := by
  refine Caps.density (coordinates C) (riemannian C) hx (fun u v => ?_)
  rw [coordinates,MetricCoordinates.fromAtlas_form (atlas C) _ hx]
  exact coefficients C hx _ _

theorem restrict_measure {E V : Set X} (hk : IsCompact E) (he : E ⊆ C.B) (hv : E ⊆ V) :
    (graph C).measure.restrict (C.graph '' E) =
      ((Caps.induced V C.graphDensity).restrict E).map C.graph := by
  let Q := coordinates C
  letI : SecondCountableTopology C.Γ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hE := hk.measurableSet
  have hs : E ⊆ Q.source := he
  have hd : EqOn C.graphDensity (Q.density b₃ (metric C)) E :=
    fun _ hx => (graph_density C (he hx)).symm
  have hf := Caps.measure Q (riemannian C) hE hs hv hd
  have hχ (x) (hx : x ∈ E) : (Q.toFun x).val = C.graph x := param_val C (he hx)
  have heq : (Subtype.val : C.Γ → Bel.ChartPoint) ⁻¹' (C.graph '' E) = Q.toFun '' E := by
    ext z
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,Subtype.ext ((hχ x hx).trans h)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(hχ x hx).symm⟩
  let μ := (Caps.induced V C.graphDensity).restrict E
  have hm : AEMeasurable Q.toFun μ := by
    unfold μ Caps.induced
    rw [restrict_withDensity hE,Measure.restrict_restrict_of_subset hv]
    exact ((Q.parametrization.continuousOn.mono hs).aemeasurable hE).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hg := hk.image_of_continuousOn (C.continuous_graph.mono he)
  change ((volumeMeasure (riemannian C)).map (Subtype.val : C.Γ → Bel.ChartPoint)).restrict
    (C.graph '' E) = μ.map C.graph
  rw [Measure.restrict_map measurable_subtype_coe hg.measurableSet,heq,← hf,
    AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hm]
  exact Measure.map_congr ((ae_restrict_mem hE).mono fun _ hx => hχ _ hx)

end Curvature.Regional.GraphAtlas

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Base W F A)

theorem bel_initialMeasure :
    I.belRegion.initialMeasure = (I.G.inducedA.restrict I.G.graphBase).map I.G.graph := by
  rw [Bel.Region.initialMeasure,I.region_initial,← I.G.graph_base_image]
  exact Regional.GraphAtlas.restrict_measure I.cut I.G.graph_base_compact I.G.graph_base_sub
    (I.G.graph_base_sub.trans (ball_subset_ball F.outer.le))

end Curvature.Registration.Family.Base
