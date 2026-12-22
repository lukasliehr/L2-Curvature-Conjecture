import Curvature.Initial.LowBounds.Velocity
import Curvature.Initial.PrefixTilt.Frame
import Curvature.Initial.CapIncrements.Chain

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


open Sobolev (classicalGradient)

def derivativeCost := 4 * (4 * (K * 1296) + 2430)

theorem derivativeCost_nonneg : 0 ≤ derivativeCost := by
  have := K_pos
  unfold derivativeCost
  positivity

theorem two_square {f : Fin 2 → ℝ} {M : ℝ} (hu : ∀ i, 0 ≤ f i)
    (hh : ∀ i, f i ≤ M) :
    √(∑ i, f i^2) ≤ 2 * M :=
  (Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => hu i,
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hu i⟩).trans
      ((Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i).trans_eq (by simp))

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


open NormalLapseEstimate (W)
open LapseCoefficients (sample sample_mem sample_smooth sample_bound W_nonneg)
local notation "ω" => W c' g' f' dt'
local notation "V" => F.drift g w
variable {s : ℝ} (hs : s ∈ times 2) (y : Plane)
local notation "X" => F.X w (s,y)

include H he

theorem christ_le {z : Label} (hz : z ∈ box 2) (Y Z : Ambient) :
    ‖Chart.christoffel (field g) (F.X w z) Y Z‖ ≤
      243 * partialLength g' (Φ f' z) * ‖Y‖ * ‖Z‖ := by
  obtain ⟨Y,rfl⟩ := (Local.iso (F.orthogonal w)).surjective Y
  obtain ⟨Z,rfl⟩ := (Local.iso (F.orthogonal w)).surjective Z
  rw [position he hz,Local.iso_apply,Local.iso_apply,← Continuity.Rotation.christoffel
    (F.orthogonal w) H.prepared.metric H.prepared.positive,
    Local.norm_map (F.orthogonal w),Local.norm_map (F.orthogonal w),Local.norm_map (F.orthogonal w)]
  exact PrefixTilt.christ_le H.measures _ _ _

include hs

theorem leaf_gradient (i : Fin 2) :
    ‖fderivWithin ℝ V (F.S w) X (F.leafFrame g w X i)‖ ≤ 4 * (K * 1296) * ω (s,y) := by
  let v := euclideanOperator (Phase.orthogonalizer (F.gamma g w s y)) (axis i)
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  have heq : F.leafFrame g w X i = F.push w s y v := by
    rw [Phase.leafFrame,F.u_X w hz,F.foot_X]
  have hv : ‖v‖ ≤ 2 := by
    rw [← F.foot_push w hs y v,← heq]
    refine (foot_le F w _).trans ((LapseCoefficients.euclidean (H.prepared.bounds X) _).trans_eq ?_)
    rw [length,F.frame_pair H.prepared.positive w (F.mem w hz) i i,if_pos rfl,Real.sqrt_one,mul_one]
  have hn := K_pos
  have hw := W_nonneg H (s := s) y
  have hh := CapIncrements.op_norm _ (by positivity : 0 ≤ K * 1296 * ω (s,y))
    (velocity_partial H he hs y)
  rw [heq,← ContinuousLinearMap.comp_apply,← velocity_derivative H he hs]
  exact ((fderiv ℝ (velocity F g w s) y).le_opNorm v).trans
    ((mul_le_mul hh hv (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem leaf_bound :
    F.vectorPLength g w V X ≤ derivativeCost * ω (s,y) := by
  have hz : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  rw [Phase.vectorPLength]
  refine (two_square (M := 2 * (4 * (K * 1296) + 2430) * ω (s,y))
    (fun _ => Real.sqrt_nonneg _) (fun i => ?_)).trans_eq (by unfold derivativeCost; ring)
  let Y := F.leafFrame g w X i
  have hY : ‖Y‖ ≤ 2 := by
    refine (LapseCoefficients.euclidean (H.prepared.bounds X) _).trans_eq ?_
    unfold Y
    rw [length,F.frame_pair H.prepared.positive w (F.mem w hz) i i,if_pos rfl,Real.sqrt_one,mul_one]
  have hc : partialLength g' (Φ f' (s,y)) ≤ ω (s,y) :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hg := (christ_le H he hz Y (V X)).trans
    (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hY (norm_nonneg _)
      (mul_nonneg (by norm_num) (W_nonneg H (s := s) y))) (velocity_le H he hz) (norm_nonneg _)
        (by have := W_nonneg H (s := s) y; positivity))
  rw [Phase.vectorD]
  refine (length_le (H.prepared.bounds _) _).trans ?_
  exact (mul_le_mul_of_nonneg_left
    ((norm_add_le ..).trans (add_le_add (leaf_gradient H he hs y i) hg)) (by norm_num)).trans_eq
      (by ring)

theorem plane_bound :
    ‖classicalGradient (fun z => components F g w (s,z)) y‖ ≤ derivativeCost * ω (s,y) := by
  have heq : (fun z => components F g w (s,z)) =
      (Parabolic.Graph.horizontal.comp (euclideanOperator (Q)ᵀ)) ∘ velocity F g w s := rfl
  rw [heq,← Real.sqrt_sq (norm_nonneg _),PiLp.norm_sq_eq_of_L2]
  have hk := K_pos
  refine (two_square (M := K * 1296 * ω (s,y)) (fun _ => norm_nonneg _) (fun i => ?_)).trans ?_
  swap
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold derivativeCost; linarith) (W_nonneg H (s := s) y)
  rw [classicalGradient,WithLp.ofLp_toLp,
    (((Parabolic.Graph.horizontal.comp (euclideanOperator (Q)ᵀ)).hasFDerivAt).comp y
      (velocity_smooth H he hs y).hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  exact (foot_le F w _).trans (velocity_partial H he hs y i)

end Curvature.Initial.LowBounds
