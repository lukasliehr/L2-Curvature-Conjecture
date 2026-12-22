import Curvature.Initial.ShellAngular.Estimate
import Curvature.Initial.ShellAngular.Words

/-!
# One bound for the two angular orders

The only spatial input needed here is the ordered jet estimate
through order two. No higher order enters the constants in the
implicit argument or its smallness threshold.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ShellAngular
open Continuity (times box)
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane Φ point pointMap slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event)
open OverlapCylinder (ℓ)
open Extension.Classical (Matrix3)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open ForcedStrip (Phase)
open SelectedAngular (Seed pointSize hessian mixed secondSize mixedSize)
open CutoffData (R)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


open Coercivity (radial radial_unit)
open SelectedRound (extension)
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

variable {V : Seed} {m : ℝ} {w : Sphere} {x : Ambient}

open Parabolic.Interior.Mixed (Word jet)

def constant (M K : ℝ) :=
  max 1 (max (6 * rotationCost * M) (secondCost K rotationCost M))

theorem constant_one (M K : ℝ) : 1 ≤ constant M K := le_max_left ..

variable {K M η : ℝ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hη : 0 < η) (hsmall : η ≤ 1)

include hM hK hη hsmall

theorem combined {X : Label →L[ℝ] Ambient} {f : Label → ℝ} {z : Label}
    {s : ℝ} {T : Rotation} {p : Ambient} {g : Plane → ℝ} {l : Plane}
    (hS : Spatial V x w (M*η) X f z)
    (hP : Parameter V x w (M*η) rotationCost s T p g l)
    (hsp : ∀ l : Word, l.length ≤ 2 → |jet l f z| ≤ K * η)
    {a b : Plane} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |fderiv ℝ g l a| ≤ constant M K * η ∧ |dd g l b a| ≤ constant M K * η := by
  have hm := mul_le_of_le_one_right (zero_le_one.trans hM) hsmall
  have hh : 0 ≤ spatialCost K M * η := by unfold spatialCost; positivity
  have hk : 2 * (9 * (K*η)) * (1+M*η)^2 ≤ spatialCost K M * η := by
    refine le_trans (b := 2 * (9 * (K*η)) * (1+M)^2) ?_ ?_
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl hm) 2) (by positivity)
    unfold spatialCost
    exact le_of_eq (by ring)
  have he (v t : Ambient) :
      |dd (extension V) (x,w.val) (v,0) (t,0)| ≤ spatialCost K M * η * ‖v‖ * ‖t‖ :=
    (hS.bound (by positivity : 0 ≤ 9 * (K * η))
      (spatial_hessian_bound hS.smooth hsp) v t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
        (norm_nonneg _))
  constructor
  · refine (hP.first_bound ha).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hη.le
  refine (hP.second_bound hm hh he hb ha).trans ?_
  refine le_trans (b := secondCost K rotationCost M * η) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hη.le)
  unfold secondCost
  ring

end Curvature.Initial.ShellAngular
