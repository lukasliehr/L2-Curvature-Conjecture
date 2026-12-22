import Curvature.Initial.SelectedTheta.Identity
import Curvature.Initial.SelectedTheta.Frame

/-!
# Pointwise bounds for the full extended form and its derivative

The normal derivative and the two normal value slots enter the
same Cartesian frame sums as the tangential ones.
-/

open Filter MeasureTheory Set
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedTheta
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat form)
open Inversion (Seed)
open SelectedCartesian (firstLength second secondLength)
open Continuity (length frame norm₂ norm₃)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

private theorem combination {a b c d e f Y Z : ℝ} (ha : |a| ≤ Z) (hb : |b| ≤ Y)
    (hc : |c| ≤ Y) (hd : |d| ≤ 1) (he : |e| ≤ Z) (hf : |f| ≤ Y^2) :
    |a - b * c - d * (e + f)| ≤ 2 * (Z + Y^2) := by
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  have h₁ : |a - b * c| ≤ Z + Y^2 := by
    refine (abs_sub ..).trans (add_le_add ha ?_)
    rw [abs_mul,sq]
    exact mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb)
  exact (add_le_add h₁ (mul_le_mul hd ((abs_add_le ..).trans
    (add_le_add he hf)) (abs_nonneg _) zero_le_one)).trans_eq (by ring)

variable {g : Field} {u : Seed} (r : Bounds.Regular g u) (w : Sphere)
local notation "N" => r.N w
local notation "A" => r.cartesian.nabla (r.N w)
local notation "B" => second r.cartesian (r.N w)
local notation "Y" => firstLength r.cartesian (r.N w)
local notation "Z" => secondLength r.cartesian (r.N w)

theorem normal_entry (x : Ambient) (i : Fin 3) :
    |r.cartesian.dot x (N x) (frame (g x) i)| ≤ 1 :=
  (pair_frame (r.metric.positive x) _ _).trans_eq (normal_length r w x)

theorem acceleration_entry (x : Ambient) (i : Fin 3) :
    |r.cartesian.dot x (A x (N x)) (frame (g x) i)| ≤ Y x := by
  simpa only [normal_length r w,mul_one] using first_frame r w x (N x) i

theorem normal_derivative_entry (x : Ambient) (j i : Fin 3) :
    |r.cartesian.dot x (A x (frame (g x) j)) (frame (g x) i)| ≤ Y x :=
  (pair_frame (r.metric.positive x) _ _).trans (column r w x j)

theorem theta_entry (x : Ambient) (j i : Fin 3) :
    |r.theta w x (frame (g x) j) (frame (g x) i)| ≤ 2 * Y x := by
  rw [scalar]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (normal_derivative_entry r w x j i)
    (mul_le_mul (normal_entry r w x j) (acceleration_entry r w x i)
      (abs_nonneg _) zero_le_one)).trans_eq (by ring)

theorem derivative_entry (x : Ambient) (a j i : Fin 3) :
    |Chart.formD r.cartesian.dot (r.theta w) x
      (frame (g x) a) (frame (g x) j) (frame (g x) i)| ≤ 2 * (Z x + Y x ^ 2) := by
  rw [derivative,map_add,add_apply]
  refine combination ?_ (normal_derivative_entry r w x a j) (acceleration_entry r w x i)
    (normal_entry r w x j) ?_ ?_
  · simpa only [unit_frame r,mul_one] using second_frame r w x a i (frame (g x) j)
  · simpa only [normal_length r w,mul_one] using second_frame r w x a i (N x)
  · rw [sq]
    exact (first_frame r w x _ i).trans
      (mul_le_mul_of_nonneg_left (column r w x a) (Real.sqrt_nonneg _))

private theorem sum_three {f : Fin 3 → ℝ} {a : ℝ} (hf : ∀ i, f i ≤ a) :
    ∑ i, f i ≤ 3*a :=
  (Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i).trans_eq (by simp)

theorem theta_le (x : Ambient) : thetaLength r w x ≤ 6 * Y x := by
  have hh : 0 ≤ Y x := Real.sqrt_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have he (j i) := (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (theta_entry r w x j i) 2)
  exact (sum_three fun j => sum_three (he j)).trans_eq (by ring)

theorem nablaTheta_le (x : Ambient) : nablaThetaLength r w x ≤ 12 * (Z x + Y x ^ 2) := by
  have hz : 0 ≤ Z x := Real.sqrt_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have he (a j i) := (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (derivative_entry r w x a j i) 2)
  exact (sum_three fun a => sum_three fun j => sum_three (he a j)).trans
    (by linarith only [sq_nonneg (Z x + Y x ^ 2)])

end Curvature.Initial.SelectedTheta
