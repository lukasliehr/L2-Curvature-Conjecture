import Curvature.Initial.SelectedCartesian.Frame
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Metric

/-!
# Resolving the contracted derivative slots in a metric frame

The input metric is used throughout. The frame bounds do not lose an
ellipticity factor when a normal or its first derivative fills a slot.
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
open Continuity (length frame)
open ForcedStrip.VectorTrace.Elliptic (frame_sq)
open ForcedStrip.FirstNormal (ambient_linear_le)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

theorem pair_frame {G : Mat 3} (hp : G.PosDef) (u : Ambient) (i : Fin 3) :
    |form G u (frame G i)| ≤ length G u := by
  apply le_of_sq_le_sq _ (show 0 ≤ length G u from Real.sqrt_nonneg _)
  rw [sq_abs,← frame_sq hp]
  exact Finset.single_le_sum (f := fun j => form G u (frame G j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem linear_frame {G : Mat 3} (hp : G.PosDef) (A : Ambient →L[ℝ] Ambient)
    (v : Ambient) (i : Fin 3) :
    |form G (A v) (frame G i)| ≤
      √(∑ j, length G (A (frame G j)) ^ 2) * length G v := by
  let L := ((form G).flip (frame G i)).comp A
  have hh : ‖L v‖ ≤ √(∑ j, ‖L (frame G j)‖ ^ 2) * length G v :=
    ambient_linear_le hp L.toLinearMap v
  have he (j : Fin 3) : ‖L (frame G j)‖ ^ 2 ≤ length G (A (frame G j)) ^ 2 := by
    change ‖form G (A (frame G j)) (frame G i)‖ ^ 2 ≤ _
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (pair_frame hp (A (frame G j)) i) 2
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => he j)) (show 0 ≤ length G v from Real.sqrt_nonneg _))

variable {g : Field} {u : Seed} (r : Bounds.Regular g u) (w : Sphere)
local notation "N" => r.N w
local notation "A" => r.cartesian.nabla (r.N w)
local notation "B" => second r.cartesian (r.N w)
local notation "Y" => firstLength r.cartesian (r.N w)
local notation "Z" => secondLength r.cartesian (r.N w)

theorem normal_length (x : Ambient) : length (g x) (N x) = 1 := by
  change √(r.cartesian.dot x (N x) (N x)) = _
  rw [(r.phase w).unit (mem_univ x),Real.sqrt_one]

theorem column (x : Ambient) (i : Fin 3) :
    length (g x) (A x (frame (g x) i)) ≤ Y x :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => length (g x) (A x (frame (g x) j))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem first_frame (x v : Ambient) (i : Fin 3) :
    |r.cartesian.dot x (A x v) (frame (g x) i)| ≤ Y x * length (g x) v :=
  linear_frame (r.metric.positive x) (A x) v i

theorem second_frame (x : Ambient) (a i : Fin 3) (v : Ambient) :
    |r.cartesian.dot x (B x (frame (g x) a) v) (frame (g x) i)| ≤ Z x * length (g x) v := by
  let e := frame (g x)
  let T := fderiv ℝ A x (e a) + (r.cartesian.Γ x (e a)).comp (A x) -
    (A x).comp (r.cartesian.Γ x (e a))
  have hs : √(∑ j, length (g x) (T (e j)) ^ 2) ≤ Z x := by
    refine Real.sqrt_le_sqrt ?_
    exact Finset.single_le_sum (f := fun k => ∑ j, length (g x) (B x (e k) (e j))^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact (linear_frame (r.metric.positive x) T v i).trans
    (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _))

theorem unit_frame (r : Bounds.Regular g u) (x : Ambient) (i : Fin 3) :
    length (g x) (frame (g x) i) = 1 := by
  rw [length,frame,Continuity.frame_pairing (r.metric.positive x),real_inner_self_eq_norm_sq,
    Sobolev.norm_axis,one_pow,Real.sqrt_one]

end Curvature.Initial.SelectedTheta
