import Curvature.SpatialCap.Setting.Density

/-!
# Smooth full faces in a comparison cylinder

Definition 128.1 (`st:spatial-cap:setting`), (C6)–(C8). The complete
level is straightened in coordinates preserving the clock. The
normal covector of this level annihilates exactly the vectors
orthogonal to its null generator. Normalization uses the observer
of the comparison cylinder.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

variable {p : Parameters}

structure Face (C : Cylinder p) where
  y : ℝ → X ≃ₘ^∞⟮S,S⟯ X
  smooth : ChartSmooth slab (fun z => y z.1 z.2)
  inverse : ChartSmooth slab (fun z => (y z.1).symm z.2)
  comparison : ∀ t ∈ times, ∀ u, Comparable p.Λ
    (pullForm (fderiv ℝ (y t).symm u) (C.slice (t,(y t).symm u)))
  v : ℝ
  L : ChartPoint → ChartPoint
  regular : ChartSmooth {z ∈ slab | y z.1 z.2 0 = v} L
  null : ∀ z ∈ {z ∈ slab | y z.1 z.2 0 = v}, C.g z (L z) (L z) = 0
  normal : ∀ z ∈ {z ∈ slab | y z.1 z.2 0 = v}, ∀ w,
    C.g z (L z) w = 0 ↔ fderivWithin ℝ (fun u : ChartPoint => y u.1 u.2 0) slab z w = 0
  normalized : ∀ z ∈ p.K, y z.1 z.2 0 = v → C.g z (L z) (C.T z) = -1
  future : ∀ z ∈ {z ∈ slab | y z.1 z.2 0 = v}, C.g z (L z) (C.future z) < 0

namespace Face
variable {C : Cylinder p} (H : Face C) {z : ChartPoint}

def level : Set ChartPoint := {z ∈ slab | H.y z.1 z.2 0 = H.v}
def inside : Set ChartPoint := H.level ∩ p.K
def sectionAt (t : ℝ) : Set X := {x | (t,x) ∈ H.level}
def closedSection (t : ℝ) := H.sectionAt t ∩ closedBall (0:X) (p.R t)
def cutSection (R : Region C) (t : ℝ) := H.sectionAt t ∩ R.cut t
def N (z : ChartPoint) := H.L z - C.T z

theorem section_eq (R : Region C) {t : ℝ} (ht : t ∈ p.window) :
    H.cutSection R t = H.closedSection t ∩ {x | R.h x ≤ t} := by
  ext x
  simp only [cutSection,closedSection,mem_inter_iff,R.cut_iff,ht,true_and,
    and_assoc,mem_setOf_eq]

theorem measurable : MeasurableSet H.inside := by
  have hc : ContinuousOn (fun z : ChartPoint => H.y z.1 z.2 0) slab :=
    (EuclideanSpace.proj _).continuous.comp_continuousOn H.smooth.smoothOn.continuousOn
  have hh : IsClosed slab := isClosed_Icc.prod isClosed_univ
  exact (hh.isClosed_eq hc continuousOn_const).measurableSet.inter p.measurable

theorem perpendicular (hz : z ∈ H.inside) : C.g z (H.N z) (C.T z) = 0 := by
  rw [N,map_sub,sub_apply,H.normalized z hz.2 hz.1.2,C.unit hz.2,sub_self]

theorem spatial (hz : z ∈ H.inside) : (H.N z).1 = 0 :=
  (C.spatial_iff hz.2 _).mp ((C.symm hz.1.1 _ _).trans (H.perpendicular hz))

theorem unit (hz : z ∈ H.inside) : C.g z (H.N z) (H.N z) = 1 := by
  rw [N,map_sub (C.g z),sub_apply,map_sub,map_sub,H.null z hz.1,H.normalized z hz.2 hz.1.2,
    C.unit hz.2,C.symm hz.1.1 (C.T z) (H.L z),H.normalized z hz.2 hz.1.2]
  norm_num

theorem generator (z : ChartPoint) : H.L z = C.T z + H.N z := by rw [N,add_sub_cancel]

theorem tangent_iff (hz : z ∈ H.inside) (w : ChartPoint) :
    w.1 = 0 ∧ fderivWithin ℝ (fun z : ChartPoint => H.y z.1 z.2 0) slab z w = 0 ↔
      C.g z (C.T z) w = 0 ∧ C.g z (H.N z) w = 0 := by
  rw [← C.spatial_iff hz.2,← H.normal _ hz.1,N,map_sub,sub_apply]
  exact ⟨fun h => ⟨h.1,by rw [h.2,h.1,sub_zero]⟩,
    fun h => ⟨h.1,(sub_eq_zero.mp h.2).trans h.1⟩⟩

end Face
end Curvature.SpatialCap
