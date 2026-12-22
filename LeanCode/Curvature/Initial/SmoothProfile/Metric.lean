import Curvature.Initial.PacketInput.Profile
import Curvature.Initial.ScaledDirections.Basic
import Curvature.Initial.CapIncrements.Chain
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Metric lengths and Cartesian operator norms

The ellipticity bounds of (G1) compare each vector and each
covector with its metric length. For Christoffel symbols use
the actual Cartesian array from (G4).
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ContDiff Topology Manifold Real RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SmoothProfile
open Angular (Sphere Space planeAt)
open CapArea (frame)
open Bounds (State)
open PacketInput (Parameters Input Word)
open Optical.NormalData (plus)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open DiagonalCaps (Geometry)
open Sobolev (axis)
open ForcedStrip.Low (symbolLength symbols)

namespace Metric
variable (G : Geometry) (x v u : Space)

theorem nonneg : 0 ≤ G.metric.length x v := Real.sqrt_nonneg _

theorem euclidean : ‖v‖ ≤ 2 * G.metric.length x v := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (nonneg ..))
  rw [mul_pow,G.metric.length_sq (mem_univ x)]
  have he : 1/2 * ‖v‖^2 ≤ G.metric.dot x v v := (G.elliptic x v).1
  nlinarith [sq_nonneg ‖v‖]

theorem length_le : G.metric.length x v ≤ 2 * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [G.metric.length_sq (mem_univ x)]
  have he : G.metric.dot x v v ≤ 2 * ‖v‖^2 := (G.elliptic x v).2
  nlinarith [sq_nonneg ‖v‖]

theorem dot_le : ‖G.metric.dot x v u‖ ≤ G.metric.length x v * G.metric.length x u := by
  have hh (t : ℝ) : 0 ≤ G.metric.dot x v v * (t*t) +
      (2*G.metric.dot x v u) * t + G.metric.dot x u u := by
    have hc : 0 ≤ G.metric.dot x (t • v + u) (t • v + u) :=
      (show 0 ≤ 1/2 * ‖t • v + u‖^2 by positivity).trans (G.elliptic x _).1
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,
      G.metric.symmetric (mem_univ x) u v] at hc
    linarith
  have he := discrim_le_zero hh
  rw [discrim] at he
  apply le_of_sq_le_sq _ (mul_nonneg (nonneg ..) (nonneg ..))
  rw [Real.norm_eq_abs,sq_abs,mul_pow,G.metric.length_sq (mem_univ x),G.metric.length_sq (mem_univ x)]
  linarith

theorem derivative (f : Space → ℝ) :
    ‖fderiv ℝ f x‖ ≤ 2 * G.gradLength f x := by
  have hp : 0 ≤ G.gradLength f x := nonneg ..
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [← G.metric.gradient_pair (mem_univ x)]
  refine (dot_le ..).trans ?_
  rw [mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (length_le ..) hp

theorem gradient (f : Space → ℝ) :
    G.gradLength f x ≤ 2 * ‖fderiv ℝ f x‖ := by
  let V := G.metric.grad f x
  have hh : G.gradLength f x ^ 2 = fderiv ℝ f x V :=
    (G.metric.length_sq (mem_univ x) V).trans (G.metric.gradient_pair (mem_univ x) f V)
  rcases (nonneg G x V).eq_or_lt with he|he
  · exact he.symm.le.trans (by positivity)
  apply le_of_mul_le_mul_right _ he
  change G.gradLength f x * G.gradLength f x ≤ _ * G.gradLength f x
  rw [← sq,hh,mul_comm (2:ℝ),mul_assoc]
  exact (le_abs_self _).trans (((fderiv ℝ f x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (euclidean ..) (norm_nonneg _)))

theorem unit {v : Space} (hv : G.metric.length x v = 1) : ‖v‖ ≤ 2 :=
  (euclidean ..).trans_eq (by rw [hv,mul_one])

end Metric

private theorem apply_axes (L : Space →L[ℝ] Space) (v : Space) {c : ℝ}
    (h : ∀ i, ‖L (axis i)‖ ≤ c) : ‖L v‖ ≤ 3*c*‖v‖ := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_smul,norm_smul]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _)).trans_eq
      (by simp; ring)

theorem gamma {P : Parameters} {ε : ℝ} (D : Input P ε) (x v u : Space) :
    ‖D.geometry.metric.Γ x v u‖ ≤ 27 * symbolLength D.g x * ‖v‖ * ‖u‖ := by
  let L := D.geometry.metric.Γ x
  refine (apply_axes (L v) u (c := 3 * (3 * symbolLength D.g x) * ‖v‖) ?_).trans_eq (by ring)
  intro k
  refine apply_axes (L.flip (axis k)) v fun j => CapIncrements.norm_coord fun i => ?_
  have he : L (axis j) (axis k) i = RicciCoordinates.Γ D.g i j k x :=
    (RicciCoordinates.Γ_chart D.geometry.metric.metric₂ D.graph.metric.smooth.contDiffOn
      (mem_univ x) i j k).symm
  change |L (axis j) (axis k) i| ≤ _
  rw [he]
  exact PiLp.norm_apply_le (symbols D.g x) (i,j,k)

end Curvature.Initial.SmoothProfile
