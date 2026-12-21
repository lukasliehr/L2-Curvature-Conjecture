import Curvature.Regional.ChartMeasures.Metric

/-!
# Transport of the regional leaf measure at every time

Lemma 120.15 (`st:a20-low-transfer-masks:balance`). The earlier graph
can meet a slice in positive measure. We first identify its actual
closed trace and then transfer the induced three-dimensional volume.
This holds for every original time and for empty traces.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional.Balance.Chart
open Registration
open Bel (ChartPoint ChartSpace Region)
local notation "S" => 𝓘(ℝ,ChartSpace)

variable {terminal : Bool} {R : UnitSlab terminal} {B : Region} (A : Chart R B) (r : R.J)
attribute [local instance] UnitPhase.leafCountable

theorem leaf_image :
    A.leafChart r '' (Prod.snd '' (B.omega ∩ B.leaf r.val)) = R.j r ⁻¹' A.D := by
  ext p
  constructor
  · rintro ⟨x,⟨⟨t,x⟩,⟨h,hO,ht⟩,rfl⟩,rfl⟩
    change t = r.val at ht
    subst t
    exact ⟨(r.val,x),h,(A.leafChart_apply r hO).symm⟩
  · rintro ⟨⟨t,x⟩,h,hx⟩
    have ho := B.omega_subset h
    have ht : t = r.val := (A.clock _ ho).symm.trans ((congrArg R.τ hx).trans p.property)
    subst t
    exact ⟨x,⟨(r.val,x),⟨h,ho,rfl⟩,rfl⟩,Subtype.ext ((A.leafChart_apply r ho).trans hx)⟩

theorem leaf_map :
    ((B.leafMeasure r.val).restrict (B.omega ∩ B.leaf r.val)).map A.Y =
      ((R.μ r).restrict (R.j r ⁻¹' A.D)).map (R.j r) := by
  let T := B.omega ∩ B.leaf r.val
  let E := Prod.snd '' T
  let i : ChartSpace → ChartPoint := fun x => (r.val,x)
  have hc : IsCompact T := B.compact_leaf _ B.compact B.omega_subset
  have he : MeasurableSet E := (hc.image continuous_snd).measurableSet
  have hs : E ⊆ B.spatialSlice r.val := (B.projection_leaf r.val
    (show T ⊆ B.leaf r.val from inter_subset_right)).2.1
  let m := Family.Caps.induced E (fun x => B.leafDensity (i x))
  have hr : IsRiemannian S (R.γ r) := (R.slab.level r).spatial
  have hm : m.map (A.leafChart r) = (R.μ r).restrict (R.j r ⁻¹' A.D) := by
    have hi := Family.Caps.measure (A.leafCoordinates r) hr he hs
      (V := E) Subset.rfl (ρ := fun x => B.leafDensity (i x)) (fun _ hx => A.leaf_density r (hs hx))
    rw [Family.Caps.induced,restrict_withDensity he,Measure.restrict_restrict_of_subset (Subset.rfl : E ⊆ E)] at hi
    rw [← A.leaf_image r]
    exact hi
  have hb : (B.leafMeasure r.val).restrict T = m.map i :=
    B.leaf_restrict r.val hc inter_subset_right
  have hy : AEMeasurable A.Y (m.map i) := by
    rw [← hb]
    exact (A.smooth.continuousOn.mono (show T ⊆ B.O from inter_subset_left.trans
      B.omega_subset)).aemeasurable hc.measurableSet
  have hp : AEMeasurable (A.leafChart r) m :=
    (((A.leafChart r).continuousOn.mono hs).aemeasurable he).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [hb,← hm,AEMeasurable.map_map_of_aemeasurable hy measurable_prodMk_left.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (show Measurable (R.j r) from measurable_subtype_coe).aemeasurable hp]
  exact Measure.map_congr ((ae_restrict_mem (μ := volume) he).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le |>.mono fun x hx =>
      (A.leafChart_apply r (hs hx)).symm)

end Curvature.Regional.Balance.Chart
