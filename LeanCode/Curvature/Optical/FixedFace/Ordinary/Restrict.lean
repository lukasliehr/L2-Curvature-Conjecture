import Curvature.Optical.FixedFace.Ordinary.Data
import Curvature.Optical.FixedFace.Ordinary.Prefix

/-!
# Prefixes of the ordinary face data

For `st:fd109-2:ordinary-data` and `st:first-optical:fixed-ordinary:energy`. On `[0,s']` with
`0 < s' ≤ s` the face, the lapse, the initial cap and the curvature frame are the same. The other
bounds decrease, so the ordinary bounds persist with the same constants.
-/

open Filter Function Module Set
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Cylinder (Base domain)
open Heat.Plane (X)
open MeasureTheory
open NormalizedPhase.Interval

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} {C : Charts B K} {v s s' h : ℝ}

theorem prefix_time (hs : s ∈ Ioc 0 S) (hs' : s' ∈ Ioc 0 s) : s' ∈ Ioc 0 S :=
  ⟨hs'.1,hs'.2.trans hs.2⟩

namespace Charts

variable (C v)

/-- The plane energy over a prefix is the restriction of the plane energy of the face. -/
theorem plane_prefix (hs : s ∈ Ioc 0 S) (hs' : s' ∈ Ioc 0 s) :
    (C.plane v (prefix_time hs hs')).Prefix (C.plane v hs) where
  le := hs'.2
  sections t ht := by
    have he (P Q : Heat.Plane.Comparable K) (h : P.g = Q.g) : P = Q := by
      cases P
      cases Q
      cases h
      rfl
    refine he _ _ (funext fun y => ?_)
    exact (C.sections_eq v (prefix_time hs hs') ht y).trans
      (C.sections_eq v hs ⟨ht.1,ht.2.trans hs'.2⟩ y).symm
  lapse _ _ := rfl
  connection _ _ := rfl

theorem curvatureSizes_prefix (hs : s ∈ Ioc 0 S) (hs' : s' ∈ Ioc 0 s) {z : Base}
    (hz : z ∈ domain s') :
    C.curvatureSizes v (prefix_time hs hs') z = C.curvatureSizes v hs z := by
  have hz' : z ∈ domain s := ⟨⟨hz.1.1,hz.1.2.trans hs'.2⟩,hz.2⟩
  exact (C.curvatureSizes_eq v (prefix_time hs hs') hz ((C.cylinder v hs).nullBasis_frame hz')
    (C.null_zero v hs hz') (C.null_three v hs hz')).trans
      (C.curvatureSizes_eq v hs hz' ((C.cylinder v hs).nullBasis_frame hz')
        (C.null_zero v hs hz') (C.null_three v hs hz')).symm

end Charts

/-- **Prefixes.** Fixed face data restrict to `[0,s']` with the same constants. -/
theorem Face.restrict (F : Face C v s h) (hs' : s' ∈ Ioc 0 s) : Face C v s' h where
  time := prefix_time F.time hs'
  small := F.small
  metric := F.metric
  ray := ((C.plane_prefix v F.time hs').Q _).trans F.ray
  initial := by
    rw [(C.plane_prefix v F.time hs').cap,(C.plane_prefix v F.time hs').cap]
    exact F.initial
  energy := (add_le_add (add_le_add ((C.plane_prefix v F.time hs').bulk _ 2)
    ((C.plane_prefix v F.time hs').bulk_gradient _ 2))
      ((C.plane_prefix v F.time hs').bulk_DL (C.shear_smooth v F.time) 2)).trans F.energy

/-- **Prefixes.** The ordinary bounds restrict to `[0,s']` with the same constants. -/
theorem OrdinaryFace.restrict (F : OrdinaryFace C v s h) (hs' : s' ∈ Ioc 0 s) :
    OrdinaryFace C v s' h where
  toFace := F.toFace.restrict hs'
  rays := by
    have R := C.plane_prefix v F.time hs'
    exact (add_le_add (add_le_add (add_le_add (R.Q _) (R.Q _)) (R.Q _)) (R.Q _)).trans F.rays
  energies := by
    have R := C.plane_prefix v F.time hs'
    exact (add_le_add (add_le_add (add_le_add (R.E (C.shear_smooth v F.time))
      (R.E (C.torsion_smooth v F.time))) (R.bulk _ ⊤)) (R.bulk _ ⊤)).trans F.energies
  curvature := by
    have R := C.plane_prefix v F.time hs'
    refine (Finset.sum_le_sum fun i _ => ?_).trans F.curvature
    exact (R.norm_le (fun z hz => congrFun (C.curvatureSizes_prefix v F.time hs' hz) i) 2).1
  caps := by
    have R := C.plane_prefix v F.time hs'
    simp only [R.cap]
    exact F.caps

end Curvature.Optical.FixedFace
