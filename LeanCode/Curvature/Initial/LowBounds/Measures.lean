import Curvature.Initial.LowBounds.Transport
import Curvature.Initial.SelectedStrip.Lower

/-!
# Norms under the change to rotated graph coordinates

A measurable isometry transports the metric volume restricted to
the closed region. Lower semicontinuity of the slice norms upgrades
the essential supremum in time to an ordinary supremum.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.LowBounds
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  gradA cartesian scalarGrad Na projection covVector length frame)
open SpatialBounds (partialLength vLength vSharp DqLength NvLength thetaSize firstLength secondLength)
open Local (rotate)
open RicciCoordinates (Mat grad field form)
open Sobolev (axis)
open ForcedStrip (Phase Low)
open ForcedStrip.Norms (stripLp stripSup leafLp timeSup mixedLp mixedH magnitude)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open Continuity.GeometricRotation (axes volume_map)
open Parabolic.Graph (labels)
open ForcedStrip.Norms (timeMeasure timeLp)

variable {C ε d CL CG : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))
local notation "Q" => F.Q w
local notation "R" => euclideanOperator (F.Q w)
local notation "g'" => rotate (F.Q w) g
local notation "f'" => u.solution.f
local notation "dt'" => u.solution.dt
local notation "c'" => H.prefix.cap
local notation "N'" => Parabolic.Graph.normal g' f'
local notation "a'" => Continuity.a g' f' dt'
local notation "π'" => projection g' f'
local notation "σ'" => SpatialBounds.Bounds 2 c' (F.Q w) g f' dt' ε d CL CG

variable {A : Ambient → ℝ} {B : Label → ℝ}

include he in
theorem preimage : (axes (F.orthogonal w)) ⁻¹' F.S w = region 2 f' := by
  ext x
  change R x ∈ F.X w '' box 2 ↔ x ∈ Φ f' '' box 2
  constructor
  · rintro ⟨z,hz,hx⟩
    exact ⟨z,hz,(Local.iso (F.orthogonal w)).injective ((position he hz).symm.trans hx)⟩
  rintro ⟨z,hz,rfl⟩
  exact ⟨z,hz,position he hz⟩

include H he

theorem strip_eq (ha : ∀ z ∈ box 2, A (F.X w z) = B z) (p : ℝ≥0∞) :
    stripLp F g w p A = bulk 2 g' f' p B := by
  have hm := (volume_map (F.orthogonal w) g).restrict_preimage_emb
    (axes (F.orthogonal w)).measurableEmbedding (F.S w)
  rw [preimage he] at hm
  rw [stripLp,← Curvature.Transport.norm hm]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := dV g') H.measures.closed_region.measurableSet] with x hx
  obtain ⟨z,hz,rfl⟩ := hx
  change A (R (Φ f' z)) = B (labels (times 2) f' (Φ f' z))
  rw [H.prefix.inverse hz,← position he hz,ha z hz]

theorem area_eq {s : ℝ} (hs : s ∈ times 2) :
    F.chartArea g w s = Continuity.area g' f' s := by
  unfold Phase.chartArea EntireGraph.chartArea Continuity.area
  exact congrArg (Measure.withDensity volume) (funext fun y =>
    congrArg ENNReal.ofReal (HorizontalGraph.rho_eq H he hs y))

theorem leaf_eq (ha : ∀ z ∈ box 2, A (F.X w z) = B z) {s : ℝ} (hs : s ∈ times 2) (p : ℝ≥0∞) :
    leafLp F g w s p A = eLpNorm (fun y => B (s,y)) p (Continuity.area g' f' s) := by
  rw [leafLp,area_eq H he hs]
  exact eLpNorm_congr_ae (.of_forall fun _ => ha _ ⟨hs,trivial⟩)

theorem trace_eq (ha : ∀ z ∈ box 2, A (F.X w z) = B z) (p : ℝ≥0∞) :
    timeSup (fun s => leafLp F g w s p A) = leafSup 2 g' f' p B :=
  iSup_congr fun _ => iSup_congr fun hs => leaf_eq H he ha hs p

theorem mixed_eq (ha : ∀ z ∈ box 2, A (F.X w z) = B z) (hc : ContinuousOn B (box 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p < ⊤) :
    mixedLp F g w ⊤ p A = leafSup 2 g' f' p B := by
  let L := fun s => leafLp F g w s p A
  have hh : LowerSemicontinuous (fun t : times 2 => L t) := by
    have hu := SelectedStrip.lower hc H.measures.rho_continuous hp ht
    have heq : (fun t : times 2 => L t) =
        fun t : times 2 => SelectedStrip.weighted p (Continuity.rho g' f') B t :=
      funext fun t => leaf_eq H he ha t.property _
    rw [heq]
    exact hu
  have hm : AEMeasurable L timeMeasure :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hh.measurable
  rw [mixedLp,timeLp,if_pos hm]
  exact (SelectedStrip.sup_eq_essential hh).symm.trans (trace_eq H he ha p)

end Curvature.Initial.LowBounds
