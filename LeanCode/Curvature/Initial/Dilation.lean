import Curvature.Extension.Classical.Data
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Constraints under a fixed spatial dilation

Lemma 46.2 (`st:initial-defects:normalized-data:dilation`). Use the Cartesian
constraint operators of the classical extension argument. The pullbacks
are evaluated on both slots before applying the two different weights.
The chain rules below also hold with mathlib's total derivative on
arbitrary fields, so no regularity or nondegeneracy needs to be added.
-/

open scoped Matrix
noncomputable section

namespace Curvature.Initial.Dilation

open Extension.Classical (X Matrix3 Spatial metricTrace normKsq christoffel scalarCurvature divergence)
open Extension.Radial (partial₁ basisVector)

variable (r : ℝ) (g k : X → Matrix3) (x : X)

def pullback (r : ℝ) (g : X → Matrix3) (x : X) : Matrix3 :=
  (r • (1 : Matrix3))ᵀ * g (r • x) * (r • (1 : Matrix3))

theorem pullback_eq : pullback r g x = r^2 • g (r • x) := by
  rw [pullback,Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,mul_one,smul_smul,sq]

def metric (r : ℝ) (g : X → Matrix3) (x : X) := g (r • x)

def second (r : ℝ) (k : X → Matrix3) (x : X) := r • k (r • x)

theorem normalized {r : ℝ} (hr : 0 < r) :
    (r^2)⁻¹ • pullback r g = metric r g ∧ r⁻¹ • pullback r k = second r k := by
  constructor
  · funext y
    rw [Pi.smul_apply,pullback_eq,inv_smul_smul₀ (pow_ne_zero _ hr.ne')]
    rfl
  · funext y
    rw [Pi.smul_apply,pullback_eq,sq,smul_smul,inv_mul_cancel_left₀ hr.ne']
    rfl

theorem derivative (f : X → ℝ) (i : Spatial) :
    partial₁ i (fun y => f (r • y)) x = r * partial₁ i f (r • x) := by
  rw [partial₁,partial₁,fderiv_comp_smul (f := f),smul_apply,smul_eq_mul]

theorem derivative_scaled (f : X → ℝ) (i : Spatial) :
    partial₁ i (fun y => r * f (r • y)) x = r^2 * partial₁ i f (r • x) := by
  change fderiv ℝ (r • (fun y : X => f (r • y))) x (basisVector i) = _
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul (f := f),
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,partial₁,sq,mul_assoc]

theorem trace :
    metricTrace (metric r g) (second r k) x = r * metricTrace g k (r • x) := by
  simp only [metricTrace,metric,second,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem norm_sq : normKsq (metric r g) (second r k) x = r^2 * normKsq g k (r • x) := by
  simp only [normKsq,metric,second,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gamma (a i j : Spatial) :
    christoffel partial₁ (metric r g) a i j x = r * christoffel partial₁ g a i j (r • x) := by
  have hd (p q m : Spatial) : partial₁ p (fun y => metric r g y q m) x =
      r * partial₁ p (fun y => g y q m) (r • x) :=
    derivative r x (fun y => g y q m) p
  simp only [christoffel,hd,Finset.mul_sum]
  unfold metric
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gamma_derivative (b a i j : Spatial) :
    partial₁ b (christoffel partial₁ (metric r g) a i j) x =
      r^2 * partial₁ b (christoffel partial₁ g a i j) (r • x) := by
  rw [show christoffel partial₁ (metric r g) a i j =
      fun y => r * christoffel partial₁ g a i j (r • y) from
    funext fun y => gamma r g y a i j]
  exact derivative_scaled r x _ _

theorem scalar :
    scalarCurvature partial₁ (metric r g) x = r^2 * scalarCurvature partial₁ g (r • x) := by
  simp only [scalarCurvature,gamma_derivative,gamma,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [metric,mul_left_comm (r^2),mul_add (r^2),Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem div (j : Spatial) :
    divergence partial₁ (metric r g) (second r k) x j =
      r^2 * divergence partial₁ g k (r • x) j := by
  have hd (i l : Spatial) : partial₁ i (fun y => second r k y l j) x =
      r^2 * partial₁ i (fun y => k y l j) (r • x) :=
    derivative_scaled r x (fun y => k y l j) i
  simp only [divergence,PiLp.toLp_apply,hd,gamma,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  rw [metric,mul_left_comm (r^2),mul_sub (r^2),Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [second,Matrix.smul_apply,smul_eq_mul]
    ring

theorem constraints {r : ℝ} (hr : 0 < r) :
    let h := (r^2)⁻¹ • pullback r g
    let l := r⁻¹ • pullback r k
    metricTrace h l x = r * metricTrace g k (r • x) ∧
    scalarCurvature partial₁ h x - normKsq h l x =
      r^2 * (scalarCurvature partial₁ g (r • x) - normKsq g k (r • x)) ∧
    (∀ j, divergence partial₁ h l x j = r^2 * divergence partial₁ g k (r • x) j) ∧
    ∀ a i j, christoffel partial₁ h a i j x = r * christoffel partial₁ g a i j (r • x) := by
  dsimp only
  rw [(normalized g k hr).1,(normalized g k hr).2]
  exact ⟨trace r g k x,by rw [scalar,norm_sq,mul_sub],div r g k x,gamma r g x⟩

end Curvature.Initial.Dilation
