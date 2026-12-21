import Curvature.Regional.BulkMeasures.Coordinates

/-!
# Bulk measure on a registered comparison region

Lemma 120.15 (`st:a20-low-transfer-masks:balance`). The Borel volume
of the original slab and the coordinate volume agree on every
compact cut. Half-space boundary nullity identifies the spacetime
measure with the complete chart formula at a time face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance.Chart
open Registration
open Einstein (spacetime)
open Bel (ChartPoint ChartSpace Region)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool} {R : UnitSlab terminal} {B : Region} (A : Chart R B)

theorem volume_map {D : Set ChartPoint} (hd : IsCompact D) (hs : D ⊆ B.omega) :
    (B.volumeMeasure.restrict D).map A.Y = R.dV.restrict (A.Y '' D) := by
  have he : D ⊆ B.O := hs.trans B.omega_subset
  have hc : ContinuousOn A.Y D := A.smooth.continuousOn.mono he
  have hm := hd.measurableSet
  have hi := (hd.image_of_continuousOn hc).measurableSet
  ext U hU
  have ht : MeasurableSet (A.Y ⁻¹' U ∩ D) := by
    rw [inter_comm,← Subtype.image_preimage_coe]
    exact MeasurableSet.subtype_image hm
      ((continuousOn_iff_continuous_restrict.mp hc).measurable hU)
  have hsub : U ∩ A.Y '' D ⊆ A.bulkCoordinates.target := by
    rintro _ ⟨_,x,hx,rfl⟩
    exact A.mem_target (he hx)
  have heq : A.bulkCoordinates.invFun '' (U ∩ A.Y '' D) =
      spacetime '' (A.Y ⁻¹' U ∩ D) := by
    ext y
    constructor
    · rintro ⟨_,⟨hu,x,hx,rfl⟩,rfl⟩
      exact ⟨x,⟨hu,hx⟩,congrArg spacetime (A.e.left_inv' (A.mem_source (he hx))).symm⟩
    · rintro ⟨x,⟨hu,hx⟩,rfl⟩
      exact ⟨A.Y x,⟨hu,mem_image_of_mem _ hx⟩,congrArg spacetime
        (A.e.left_inv' (A.mem_source (he hx)))⟩
  have hE : MeasurableEmbedding spacetime := spacetime.toHomeomorph.measurableEmbedding
  have hvol := volume_spacetime.restrict_image_emb hE (A.Y ⁻¹' U ∩ D)
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hm) hU,
    Measure.restrict_apply' hm,Region.volumeMeasure,withDensity_apply _ ht,
    Measure.restrict_restrict ht,inter_eq_left.mpr (inter_subset_right.trans he),
    Measure.restrict_apply hU,UnitSlab.dV,R.slab.spaceVolume_eq,
    SmoothMetric.volumeMeasure_chart _ _ A.bulkCoordinates (hU.inter hi) hsub,
    heq,← hvol.map_eq,hE.lintegral_map]
  apply setLIntegral_congr_fun ht
  intro x hx
  exact congrArg ENNReal.ofReal (A.bulk_density (he hx.2)).symm

end Curvature.Regional.Balance.Chart
