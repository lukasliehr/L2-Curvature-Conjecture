import Curvature.Registration.Family.Measures.Transfer
import Curvature.Registration.Family.Scalar.Basic
import Curvature.Registration.Family.Geometry.Coordinates
import Curvature.ScalarRegion.ClosedCuts

/-!
# Scalar faces of the registered strip

For `st:fm195-2:strip-energy`, use the global normal product as the
clock chart in the fixed-level area theorem. Equality of the measures
depends on the induced metric, the lapse and the actual phase. It even
holds for a phase defined on a smaller neighbourhood of the closed cut.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.UnitPhase
open Temporal (Model)
open Angular (Sphere)

variable {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere) (v : ℝ)
    {D : ScalarRegion.CutData} (o : ScalarRegion.Optical D D.last)

def scalarLink (hO : D.O ⊆ SpatialCap.slab)
    (hg : D.g = R.coordMetric) (hn : D.n = R.n ∘ R.Y) :
    Face.Link R (D.optics o.W o.openW o.sub) := by
  let B := D.optics o.W o.openW o.sub
  have hs : B.O ⊆ SpatialCap.slab := fun p hp => hO ⟨o.sub hp.1,hp.2⟩
  exact {
    Y := R.Y
    read := R.normalReadout
    K := D.Ω
    compact := D.compact
    sub := fun _ h => o.on_cut h
    smooth := R.Y_smooth.mono hs
    metric := fun z hz u w => by
      change R.g (R.Y z) _ _ = D.g z u w
      rw [← R.frame_eq_on B.unique hs hz,hg]
      rfl
    clock := fun z hz => R.Y_time (hs hz).1 z.2
    lapse := fun z _ => congrFun hn z
    measurable := R.normalReadout_embedding.measurable
    left := fun _ h => R.normalReadout_Y (hs h)
    right := fun p _ => R.Y_normalReadout p
    leaf := fun r => (R.label r).toHomeomorph.toOpenPartialHomeomorph
    leaf_source := fun _ => subset_univ _
    leaf_smooth := fun r => (R.label r).contMDiff.contMDiffOn
    leaf_inverse := fun r => (R.label r).symm.contMDiff.contMDiffOn
    leaf_apply := fun r x _ => R.label_val r x
  }

theorem scalar_face_of_metric (hO : D.O ⊆ SpatialCap.slab)
    (hg : D.g = R.coordMetric) (hn : D.n = R.n ∘ R.Y)
    (hu : o.phase.u = P.u θ ∘ R.Y) (hv : o.v = v) :
    (o.measure.restrict (D.Ω ∩ o.level)).map R.Y =
      ((P.μL θ v).restrict (Subtype.val ⁻¹' (R.Y '' D.Ω))).map Subtype.val := by
  subst v
  exact Face.transfer P θ o.v (scalarLink o hO hg hn) (Q := o.phase) (fun _ _ => congrFun hu _)

theorem scalar_face (hO : D.O ⊆ SpatialCap.slab) (_hW : o.W = D.tube)
    (hg : D.g = R.coordMetric) (hn : D.n = R.n ∘ R.Y)
    (hu : o.phase.u = P.u θ ∘ R.Y) (hv : o.v = v) (_hb : o.phase.b = P.b θ ∘ R.Y) :
    (o.measure.restrict (D.Ω ∩ o.level)).map R.Y =
      ((P.μL θ v).restrict (Subtype.val ⁻¹' (R.Y '' D.Ω))).map Subtype.val :=
  P.scalar_face_of_metric θ v o hO hg hn hu hv

end Curvature.Registration.UnitPhase
