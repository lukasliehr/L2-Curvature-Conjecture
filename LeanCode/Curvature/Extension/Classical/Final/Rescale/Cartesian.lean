import Curvature.Extension.Classical.Interior.System

/-!
# Dilation of the local constraint formula

The metric is pulled back as a Cartesian array of degree zero and
the second tensor with one power of the radius. The connection has
degree one. Every term in the residual has degree two.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical.Final
open Interior
open Radial (partial₁ partial₂)

variable (R : ℝ)

theorem constraint_partial_rescale (i : Spatial) (f : X → ℝ) (x : X) :
    partial₁ i (fun y => f (R • y)) x = R * partial₁ i f (R • x) := by
  rw [partial₁, fderiv_comp_smul]
  rfl

theorem constraint_partial_weighted (i : Spatial) (f : X → ℝ) (x : X) :
    partial₁ i (fun y => R * f (R • y)) x = R^2 * partial₁ i f (R • x) := by
  change fderiv ℝ (R • (fun y => f (R • y))) x (Radial.basisVector i) = _
  rw [fderiv_const_smul_field]
  change R * partial₁ i (fun y => f (R • y)) x = _
  rw [constraint_partial_rescale,sq,mul_assoc]

theorem constraint_partial_second (i j : Spatial) (f : X → ℝ) (x : X) :
    partial₂ i j (fun y => f (R • y)) x = R^2 * partial₂ i j f (R • x) := by
  have he : partial₁ j (fun y => f (R • y)) = fun y => R * partial₁ j f (R • y) :=
    funext (constraint_partial_rescale R j f)
  rw [partial₂,he,constraint_partial_weighted]
  rfl

theorem scaled_project (g k : Matrix3) : project g (R • k) = R • project g k := by
  have he : (∑ i, ∑ j, g⁻¹ i j * (R • k) i j) = R * ∑ i, ∑ j, g⁻¹ i j * k i j := by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm R]
  rw [project,project,he,smul_sub,smul_smul,mul_left_comm]

theorem connection_rescale (g : X → Matrix3) (a i j : Spatial) (x : X) :
    christoffel partial₁ (fun y => g (R • y)) a i j x = R * christoffel partial₁ g a i j (R • x) := by
  have h (a i j : Spatial) :
      partial₁ a (fun y => g (R • y) i j) x = R * partial₁ a (fun y => g y i j) (R • x) :=
    constraint_partial_rescale R a (fun y => g y i j) x
  simp only [christoffel, h, ← mul_add, ← mul_sub, mul_left_comm _ R, ← Finset.mul_sum]

theorem connection_partial_rescale (g : X → Matrix3) (k a i j : Spatial) (x : X) :
    partial₁ k (christoffel partial₁ (fun y => g (R • y)) a i j) x =
      R^2 * partial₁ k (christoffel partial₁ g a i j) (R • x) := by
  rw [show christoffel partial₁ (fun y => g (R • y)) a i j =
      fun y => R * christoffel partial₁ g a i j (R • y) from
    funext (connection_rescale R g a i j),constraint_partial_weighted]

theorem curvature_rescale (g : X → Matrix3) (x : X) :
    scalarCurvature partial₁ (fun y => g (R • y)) x =
      R^2 * scalarCurvature partial₁ g (R • x) := by
  simp only [scalarCurvature,connection_partial_rescale,connection_rescale,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm (R^2),mul_add (R^2)]
  congr 1
  apply congrArg₂ (· + ·)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem length_rescale (g k : X → Matrix3) (x : X) :
    normKsq (fun y => g (R • y)) (fun y => R • k (R • y)) x =
      R^2 * normKsq g k (R • x) := by
  simp only [normKsq,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring

theorem divergence_rescale (g k : X → Matrix3) (x : X) :
    divergence partial₁ (fun y => g (R • y)) (fun y => R • k (R • y)) x =
      R^2 • divergence partial₁ g k (R • x) := by
  have h (i l j : Spatial) :
      partial₁ i (fun y => (R • k (R • y)) l j) x =
        R^2 * partial₁ i (fun y => k y l j) (R • x) := constraint_partial_weighted R i (fun y => k y l j) x
  ext j
  simp only [divergence,WithLp.ofLp_toLp,h,connection_rescale,PiLp.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm (R^2),mul_sub (R^2),Finset.mul_sum (a := R^2)]
  congr 2
  exact Finset.sum_congr rfl fun a _ => by simp only [Matrix.smul_apply,smul_eq_mul]; ring

theorem linear_rescale (V U : X → Matrix3) (x : X) :
    localLinear (fun y => V (R • y)) (fun y => R • U (R • y)) x =
      R^2 • localLinear V U (R • x) := by
  have h₁ (i j : Spatial) :
      partial₁ i (fun y => (R • U (R • y)) i j) x =
        R^2 * partial₁ i (fun y => U y i j) (R • x) := constraint_partial_weighted R i (fun y => U y i j) x
  have h₂ (i j a b : Spatial) :
      partial₂ i j (fun y => V (R • y) a b) x =
        R^2 * partial₂ i j (fun y => V y a b) (R • x) := constraint_partial_second R i j (fun y => V y a b) x
  apply (WithLp.equiv 2 (ℝ × X)).injective
  apply Prod.ext
  · change (localLinear _ _ x).fst = R^2 * (localLinear V U (R • x)).fst
    simp only [localLinear,WithLp.fst,h₂,Finset.mul_sum,mul_sub]
  · change (localLinear _ _ x).snd = R^2 • (localLinear V U (R • x)).snd
    ext j
    simp only [localLinear,WithLp.snd,WithLp.ofLp_toLp,h₁,PiLp.smul_apply,smul_eq_mul,
      Finset.mul_sum]

end Curvature.Extension.Classical.Final
