import Curvature.Initial.LowBounds.Length

/-!
# Comparing the two tangent derivative norms

The graph formula projects the derivative slot of the ambient
field. The two orthonormal leaf directions give exactly its
projected square sum. This holds pointwise on the closed slab.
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

open ForcedStrip.LapseMultipliers (length_sq)
open Continuity (frame_resolution)
open Parabolic.Graph (X)
open Sobolev (sum_coord_axis)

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

variable {s : ℝ} (hs : s ∈ times 2) (y : Plane)
local notation "x" => F.X w (s,y)
include H he hs

theorem projection_push (v : Plane) :
    F.projection g w x (F.push w s y v) = F.push w s y v := by
  let L := F.projectionCLM g w x
  have heq (i : Fin 2) : L (F.push w s y (axis i)) = F.push w s y (axis i) := by
    rw [HorizontalGraph.push he hs]
    exact (projection_eq H he (show (s,y) ∈ box 2 from ⟨hs,trivial⟩) _).trans
      (congrArg R (Continuity.projection_X g' f' H.measures.definite _ _))
  change L (F.push w s y v) = _
  rw [← sum_coord_axis v]
  simp only [map_sum,map_smul,heq]

theorem projected_spans (V : Ambient) : ∃ a : Plane, F.projection g w x V =
    ∑ i, a i • F.leafFrame g w x i := by
  obtain ⟨Y,rfl⟩ := (Local.iso (F.orthogonal w)).surjective V
  let h := Continuity.projected g' f' (s,y) Y
  have heq : F.projection g w x (R Y) = F.push w s y h := by
    rw [projection_eq H he (show (s,y) ∈ box 2 from ⟨hs,trivial⟩),
      ← Continuity.expand_projection H.measures.definite]
    conv_rhs => rw [← sum_coord_axis h]
    simp only [map_sum,map_smul,HorizontalGraph.push he hs,h]
  rw [Local.iso_apply,heq]
  exact F.frame_spans H.prepared.positive w hs y h

theorem resolve (V : Ambient) :
    (∑ i, form (g x) V (F.leafFrame g w x i) • F.leafFrame g w x i) =
      F.projection g w x V := by
  obtain ⟨a,ha⟩ := projected_spans H he hs y V
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  have h₁ (i : Fin 2) : F.projection g w x (F.leafFrame g w x i) = F.leafFrame g w x i := by
    rw [Phase.leafFrame,F.u_X w hz,F.foot_X,projection_push H he hs]
  have h₂ (i : Fin 2) : form (g x) V (F.leafFrame g w x i) = a i := by
    have hv := F.projection_adjoint H.prepared.positive w x V (F.leafFrame g w x i)
    rw [h₁,ha] at hv
    have hp := F.frame_pair H.prepared.positive w (F.mem w hz)
    fin_cases i <;> simpa [Fin.sum_univ_two,add_apply,smul_apply,hp] using hv.symm
  simp_rw [h₂]
  exact ha.symm

theorem projected_trace (L : Ambient →L[ℝ] Ambient) :
    (∑ i, length (g x) (L (F.projection g w x (frame (g x) i))) ^ 2) =
      ∑ i, length (g x) (L (F.leafFrame g w x i)) ^ 2 := by
  let A := L.comp (F.projectionCLM g w x)
  let B := (form (g x)).bilinearComp A L
  let e := frame (g x)
  let t := F.leafFrame g w x
  have hr (v) : (∑ i, form (g x) (e i) v * B (e i) v) = B v v := by
    have hh := congrArg (fun z => B z v) (frame_resolution (H.prepared.positive x) v)
    simpa only [e,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul] using hh
  have hh (i) : B (e i) (F.projection g w x (e i)) =
      ∑ j, form (g x) (e i) (t j) * B (e i) (t j) := by
    simpa only [t,map_sum,map_smul,smul_eq_mul] using
      (congrArg (B (e i)) (resolve H he hs y (e i))).symm
  have hp (i) : A (t i) = L (t i) := by
    have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
    rw [show A (t i) = L (F.projection g w x (t i)) from rfl]
    unfold t
    rw [Phase.leafFrame,F.u_X w hz,F.foot_X,projection_push H he hs]
  simp_rw [length_sq (H.prepared.positive x)]
  change (∑ i, B (e i) (F.projection g w x (e i))) = _
  simp_rw [hh]
  rw [Finset.sum_comm]
  simp_rw [hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  change form (g x) (A (t i)) (L (t i)) = _
  rw [hp]

omit hs in
theorem tangent_length {z : Label} (hz : z ∈ box 2) :
    F.vectorPLength g w (F.gradScalar g w (F.a g w)) (F.X w z) =
      tangentLength c' g' f' dt' z := by
  obtain ⟨s₀,y₀⟩ := z
  let z := (s₀,y₀)
  let L := F.vectorDCLM g w (F.X w z) (F.gradScalar g w (F.a g w))
  let M := L.comp (F.projectionCLM g w (F.X w z))
  have hg : g' (Φ f' z) = (Q)ᵀ * g (F.X w z) * Q := by rw [position he hz]; rfl
  change √(∑ i, length (g (F.X w z)) (L (F.leafFrame g w (F.X w z) i)) ^ 2) = _
  rw [← projected_trace H he hz.1 y₀ L]
  change √(∑ i, length (g (F.X w z)) (M (frame (g (F.X w z)) i)) ^ 2) = _
  rw [frame_sum (H.prepared.positive _) (F.orthogonal w),← hg]
  simp only [M,L,z,ContinuousLinearMap.comp_apply,Phase.projectionCLM_apply,Phase.vectorDCLM_apply,
    projection_eq H he hz,grad_derivative H he hz,length_rotate he hz]
  rfl

end Curvature.Initial.LowBounds
