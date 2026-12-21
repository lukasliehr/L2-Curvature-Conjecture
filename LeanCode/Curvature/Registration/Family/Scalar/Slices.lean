import Curvature.Registration.Family.Scalar.Cut
import Curvature.Registration.Family.Cylinder.Volume

/-!
# Measures of the closed sections

The complete clock fibres in `st:fm195-2:strip-energy` are related
to the coordinate slices by the original normal labels. At times
outside the short window the restricted measure is zero. This also
identifies the values at both ends of the window.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Temporal (Model)
open Extension.Classical (Choices Setup)
open ScalarRegion (CutData)
variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

theorem time_sub : I.cut.J ⊆ I.cap.R.J.carrier := by
  intro t ht
  have hh : -(F.C * W.d) ≤ t := ht.1
  change t ∈ Icc (-1:ℝ) 0
  exact ⟨by linarith [I.G.length.2],ht.2⟩

def refTime (t : I.cut.J) : I.cap.R.J := ⟨t.val,I.time_sub t.property⟩

theorem mem_D {z : Model} (hz : z ∈ SpatialCap.slab) :
    I.cap.R.Y z ∈ I.D ↔ z ∈ I.cut.Ω := by
  rw [I.D_eq,← I.cap.R.Y_preimage (show I.cut.Ω ⊆ SpatialCap.slab from fun _ h => I.cut_sub h.1),
    mem_preimage,I.cap.R.normalReadout_Y hz]

theorem slice_preimage (t : I.cap.R.J) :
    I.cap.R.label t ⁻¹' (I.cap.R.j t ⁻¹' I.D) = I.cut.pieces t.val := by
  ext x
  exact I.mem_D (z := (t.val,x)) ⟨t.property,trivial⟩

theorem slice_eq (t : ℝ) :
    I.cut.sliceMeasure t =
      ((Family.cylinder I.cap.B I.G I.size).μ t).restrict (I.cut.pieces t) := by
  rw [CutData.sliceMeasure,CutData.μ,restrict_withDensity (I.cut.pieces_compact t).measurableSet,
    Measure.restrict_restrict_of_subset (I.cut.pieces_inside t),SpatialCap.Cylinder.μ,
    restrict_withDensity (I.cut.pieces_compact t).measurableSet]
  rfl

theorem slice_outside {t : ℝ} (ht : t ∉ I.cut.J) : I.cut.sliceMeasure t = 0 := by
  have hh : I.cut.pieces t = ∅ := eq_empty_of_forall_notMem fun _ h => ht h.1.2
  rw [CutData.sliceMeasure,hh,Measure.restrict_empty]

theorem label_embedding (t : I.cap.R.J) : MeasurableEmbedding (I.cap.R.label t) :=
  (I.cap.R.label t).toHomeomorph.toMeasurableEquiv.measurableEmbedding

theorem slice_measure (t : I.cap.R.J) :
    (I.cut.sliceMeasure t.val).map (I.cap.R.label t) =
      (I.cap.R.μ t).restrict (I.cap.R.j t ⁻¹' I.D) := by
  rw [I.slice_eq,← Family.coordMeasure I.cap.B I.G I.size t,
    (I.label_embedding t).restrict_map,I.slice_preimage]

theorem slice_eLpNorm {B : Type*} [NormedAddCommGroup B] (t : I.cap.R.J)
    (f : I.cap.R.M → B) (q : ℝ≥0∞) :
    eLpNorm (f ∘ I.cap.R.j t) q ((I.cap.R.μ t).restrict (I.cap.R.j t ⁻¹' I.D)) =
      eLpNorm (fun x => f (I.cap.R.Y (t.val,x))) q (I.cut.sliceMeasure t.val) := by
  rw [← I.slice_measure,(I.label_embedding t).eLpNorm_map_measure]
  rfl

theorem sup_eLpNorm {B : Type*} [NormedAddCommGroup B]
    (f : I.cap.R.M → B) (q : ℝ≥0∞) :
    (⨆ t : I.cap.R.J,
      eLpNorm (f ∘ I.cap.R.j t) q ((I.cap.R.μ t).restrict (I.cap.R.j t ⁻¹' I.D))) =
      ⨆ t : I.cut.J, eLpNorm (fun x => f (I.cap.R.Y (t.val,x))) q
        (I.cut.sliceMeasure t.val) := by
  simp_rw [I.slice_eLpNorm]
  refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun t => le_iSup_of_le (I.refTime t) le_rfl)
  by_cases ht : t.val ∈ I.cut.J
  · exact le_iSup_of_le (⟨t.val,ht⟩ : I.cut.J) le_rfl
  · rw [I.slice_outside ht,eLpNorm_measure_zero]
    exact zero_le

end Curvature.Registration.Family.Base
