import Curvature.Initial.TrialCurvature.Calculus
import Curvature.Initial.Incoming.Covariant

/-!
# Testing tangent tensors on ambient vectors

A Cartesian test vector can be expanded in the orthonormal metric
frame at a fixed cost. The derivative of a two-form is used in each
of its three ordered slots.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.TrialCurvature
open Parabolic.Graph (Field Ambient Label Plane Φ speed labels weight hessian spatial slope
  metric X tangent theta mean)
open Continuity (times box region bulk leafSup Prefix gradLength tangentLength thetaLength
  ricciLength tensorLength derivativeLength)
open SpatialBounds (thetaSize D2aLength partialLength)
open NormalizedPrefix (secondPartialLength)
open GraphExtension (plus U)
open RicciCoordinates (Mat form field)
open FirstOrder (stripVolume)
open Sobolev (axis)
open Local (rotate)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ} {w : Label}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

open Continuity (frame norm₂ norm₃)
open PrefixTilt.Model (parseval)
open ConnectionTrace (sum_bound)
open Incoming.Slots (derivative derivative_apply)
variable (h : GraphExtension.Chart g k b c (plus f))
    (P : Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (m : GraphMeasures.Data b g f dt)
local notation "p" => Φ f w
local notation "θ" => thetaSize P.cap g f dt
local notation "δ" => gradLength P.cap g f dt
local notation "A" => IncomingCoefficients.A g f
local notation "Z" => lowerOrder P.cap g k f dt
local notation "R" => forcing P.cap g k f dt

theorem norm₂_entry (G : Mat 3) (T : Ambient → Ambient → ℝ) (i j : Fin 3) :
    |T (frame G i) (frame G j)| ≤ norm₂ G T := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun a => T (frame G i) (frame G a)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun a => ∑ l, T (frame G a) (frame G l)^2)
        (fun _ _ => by positivity) (Finset.mem_univ _))

theorem norm₃_entry (G : Mat 3) (T : Ambient → Ambient → Ambient → ℝ) (i j k : Fin 3) :
    |T (frame G i) (frame G j) (frame G k)| ≤ norm₃ G T := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun a => T (frame G i) (frame G j) (frame G a)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)).trans
    ((Finset.single_le_sum (f := fun a => ∑ l, T (frame G i) (frame G a) (frame G l)^2)
      (fun _ _ => by positivity) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun a => ∑ j, ∑ l, T (frame G a) (frame G j) (frame G l)^2)
        (fun _ _ => by positivity) (Finset.mem_univ _)))

include h m

theorem linear_bound (x : Ambient) (L : Ambient →L[ℝ] ℝ) {B : ℝ}
    (hL : ∀ i, |L (frame (g x) i)| ≤ B) (v : Ambient) :
    |L v| ≤ 6 * ‖v‖ * B := by
  have hc (i : Fin 3) : |form (g x) (frame (g x) i) v| ≤ 2 * ‖v‖ := by
    rw [RicciCoordinates.form_symm (h.prepared.metric_symm x)]
    refine le_trans ?_ (PrefixTilt.length_le m x v)
    apply le_of_sq_le_sq _ (show 0 ≤ Continuity.length (g x) v from Real.sqrt_nonneg _)
    rw [sq_abs,parseval h]
    exact Finset.single_le_sum (f := fun j => form (g x) v (frame (g x) j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  conv_lhs => rw [← Continuity.frame_resolution (m.definite x) v]
  rw [map_sum]
  refine (sum_bound («A» := 2 * ‖v‖ * B) fun i => ?_).trans_eq (by push_cast; ring)
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul (hc i) (hL i) (abs_nonneg _) (by positivity)

theorem bilinear_bound (x : Ambient) (T : Chart.Form Ambient) (v z : Ambient) :
    |T v z| ≤ 36 * ‖v‖ * ‖z‖ * norm₂ (g x) (fun u y => T u y) := by
  have hh (i : Fin 3) := linear_bound h m x (T (frame (g x) i))
    (norm₂_entry (g x) (fun u y => T u y) i) z
  exact (linear_bound h m x (T.flip z) hh v).trans_eq (by ring)

def firstSlot (g : Field) (T : Ambient → Chart.Form Ambient) (x v z : Ambient) :
    Ambient →L[ℝ] ℝ :=
  let Γ := Chart.christoffel (field g) x
  ((fderiv ℝ T x).flip v).flip z -
    (((T x).flip z).comp (Γ.flip v) + (T x v).comp (Γ.flip z))

omit h m in
theorem firstSlot_eq (g : Field) {T : Ambient → Chart.Form Ambient} {x : Ambient}
    (hd : DifferentiableAt ℝ T x) (u v z : Ambient) :
    firstSlot g T x v z u = Chart.formD (field g) T x u v z := by
  rw [Chart.formD_apply hd]
  rfl

theorem trilinear_bound {x : Ambient} {T : Ambient → Chart.Form Ambient}
    (hd : DifferentiableAt ℝ T x) (u v z : Ambient) :
    |Chart.formD (field g) T x u v z| ≤
      216 * ‖u‖ * ‖v‖ * ‖z‖ * norm₃ (g x) (Chart.formD (field g) T x) := by
  let e := frame (g x)
  let B := norm₃ (g x) (Chart.formD (field g) T x)
  have hh (i j : Fin 3) :
      |derivative g T x (e i) (e j) z| ≤ 6 * ‖z‖ * B := by
    apply linear_bound h m x
    intro l
    rw [derivative_apply hd]
    exact norm₃_entry _ _ _ _ _
  have hv (i : Fin 3) : |firstSlot g T x v z (e i)| ≤ 6 * ‖v‖ * (6 * ‖z‖ * B) := by
    rw [firstSlot_eq _ hd,← derivative_apply hd]
    exact linear_bound h m x ((derivative g T x (e i)).flip z) (hh i) v
  rw [← firstSlot_eq _ hd]
  exact (linear_bound h m x _ hv u).trans_eq (by unfold B; ring)

end Curvature.Initial.TrialCurvature
