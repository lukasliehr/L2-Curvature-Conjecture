import Curvature.Optical.Buffer.ExteriorAngular
import Curvature.Optical.Buffer.ExteriorCoefficients

/-!
# Bounds from the prepared exterior suppliers

Lemma `st:fd115-1:exterior-input`. For fixed exterior choices there are constants, chosen before the
slab, such that every prepared buffer satisfies the bounds on all annuli `R ≤ |x| ≤ 2R` with
`R = 2^j ≥ R_*`, at all times of the closed slab and all angles. Here `E_R = e_j + η²R^{-1/2}`.
-/

open Set Manifold
open scoped ContDiff Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Optical.Buffer.PreparedBuffer

open Angular (Space Sphere)
open Dispersive (angularD)
open Exterior (radius enlargedEnvelope)
open Initial.CapArea (Frame)
open NormalData (momentum)
open PhaseSlab (roundH length₁ length₂ normalH)
open Sobolev (axis)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {P : Preparation p} {S h η I₀ : ℝ}

/-- The estimates of Lemma `st:fd115-1:exterior-input` with the constant `C` and the constants
`Cg r`, `Cu r l` at all orders. The lengths use the slice metric on spatial slots, the round metric
on angular slots and Euclidean square sums on Cartesian slots, and `m = D_xu`. -/
structure ExteriorJets (D : PreparedBuffer P S h η I₀) (C : ℝ) (Cg : ℕ → ℝ) (Cu : ℕ → ℕ → ℝ) :
    Prop where
  /-- `|∇^σd_ωN| + |∇^σd_ωb⁻¹| + |d_ωb⁻¹| ≤ C`. -/
  normal_le : ∀ j, P.R ≤ radius j → ∀ t ∈ Icc 0 S, ∀ x ∈ Exterior.annulus (radius j), ∀ θ : Sphere,
    length₂ (D.slab.slice (t,x)) (normalH D.phase (t,x) θ) +
      length₂ (.mul ℝ ℝ) (roundH (fun ν => (D.b (t,x) ν)⁻¹) θ) +
      length₁ (.mul ℝ ℝ) (angularD (fun ν => (D.b (t,x) ν)⁻¹) θ) ≤ C
  /-- `|∂_xg_t|_e + |k|_e ≤ CR^{-3/2}E_R`. -/
  coefficient_le : ∀ j, P.R ≤ radius j → ∀ t ∈ Icc 0 S, ∀ x ∈ Exterior.annulus (radius j),
    cartesianPartials 1 (fun y => coefMatrix (D.slab.slice (t,y))) x +
      ‖coefMatrix (D.slab.k (t,x))‖ ≤ C * radius j ^ (-(3/2:ℝ)) * enlargedEnvelope η D.e j
  /-- `|m|_e + |d_ωm|_e ≤ C`. -/
  momentum_le : ∀ j, P.R ≤ radius j → ∀ t ∈ Icc 0 S, ∀ x ∈ Exterior.annulus (radius j),
    ∀ θ : Sphere,
    ‖momentum D.u t x θ‖ + length₁ (innerSL ℝ) (angularD (momentum D.u t x) θ) ≤ C
  /-- `|∂_xm|_e + |d_ω∂_xm|_e ≤ CR^{-5/2}E_R`. -/
  gradient_le : ∀ j, P.R ≤ radius j → ∀ t ∈ Icc 0 S, ∀ x ∈ Exterior.annulus (radius j),
    ∀ θ : Sphere,
    cartesianPartials 1 (fun y => momentum D.u t y θ) x + √(∑ i, length₁ (innerSL ℝ)
      (angularD (fun ν => fderiv ℝ (fun y => momentum D.u t y ν) x (axis i)) θ) ^ 2) ≤
        C * radius j ^ (-(5/2:ℝ)) * enlargedEnvelope η D.e j
  /-- `|∂_x^r(g-I)| + R|∂_x^rk| ≤ C_rR^{-1/2-r}E_R`. -/
  metric_orders : ∀ r j, P.R ≤ radius j → ∀ t ∈ Icc 0 S, ∀ x ∈ Exterior.annulus (radius j),
    cartesianPartials r (fun y => coefMatrix (D.slab.slice (t,y)) - 1) x +
      radius j * cartesianPartials r (fun y => coefMatrix (D.slab.k (t,y))) x ≤
        Cg r * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j
  /-- `|∂_x^r∇_ω^l(u-t-⟨x,ω⟩)| ≤ C_{r,l}R^{-1/2-r}E_R`. -/
  phase_orders : ∀ r l j, P.R ≤ radius j → ∀ t ∈ Icc 0 S, ∀ x ∈ Exterior.annulus (radius j),
    ∀ (θ : Sphere) (b : Frame θ),
      roundPartials r l (fun z => D.u (t,z.1,z.2) - t - ⟪z.1,z.2.val⟫) x b ≤
        Cu r l * radius j ^ (-(1/2:ℝ) - r) * enlargedEnvelope η D.e j

/-- Lemma `st:fd115-1:exterior-input`. The constants depend only on the exterior choices `P`. -/
theorem exterior_input (P : Preparation p) : ∃ (C : ℝ) (Cg : ℕ → ℝ) (Cu : ℕ → ℕ → ℝ),
    0 < C ∧ (∀ r, 0 < Cg r) ∧ (∀ r l, 0 < Cu r l) ∧
      ∀ {S h η I₀ : ℝ} (D : PreparedBuffer P S h η I₀), D.ExteriorJets C Cg Cu := by
  let M := P.C 2 * (P.par.K+1)
  have h2 := P.positive 2 one_le_two
  have hM : 0 < M := mul_pos h2 (by linarith [zero_le_one.trans P.par.size])
  have hB (r : ℕ) : 0 < P.coef r := P.coefficients.positive r
  have hL : 0 ≤ √P.par.Λ * (6*M+8) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have h3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h0 := hB 0
  have h1 := hB 1
  refine ⟨√P.par.Λ * (6*M+8) + (4*M+20) + (4 * P.coef 1 + 2 * P.coef 0) + (M+4) + 4 * P.C 2,
    fun r => 2 * √3 ^ r * P.coef r,fun r l => √3 ^ r * P.C (max 1 (r+l)),by linarith,
    fun r => mul_pos (mul_pos two_pos (pow_pos h3 r)) (hB r),
    fun r l => mul_pos (pow_pos h3 r) (P.positive _ (le_max_left _ _)),
    fun {S h η I₀} D => ?_⟩
  have hE (j : ℕ) (a : ℝ) : 0 ≤ radius j ^ a * enlargedEnvelope η D.e j :=
    mul_nonneg (Real.rpow_nonneg (Exterior.radius_pos j).le _) (D.envelope_nonneg j)
  refine ⟨fun j hj t ht x hx θ => ?_,fun j hj t ht x hx => ?_,fun j hj t ht x hx θ => ?_,
    fun j hj t ht x hx θ => ?_,fun r j hj t ht x hx => D.coefficient_orders hj ht hx r,
    fun r l j hj t ht x hx θ b => D.phase_orders hj ht hx θ r l b⟩
  · exact (D.normal_jets hj ht hx θ).trans (by linarith)
  · refine (D.coefficient_jets hj ht hx).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (hE j _)
  · exact (D.momentum_jets hj ht hx θ).trans (by linarith)
  · refine (D.gradient_jets hj ht hx θ).trans ?_
    rw [mul_assoc,mul_assoc (_ + _)]
    exact mul_le_mul_of_nonneg_right (by linarith) (hE j _)

end Curvature.Optical.Buffer.PreparedBuffer
