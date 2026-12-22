import Curvature.Initial.SelectedCartesian.Connection

/-!
# Cartesian derivatives of the increasing normal

The first estimate controls the ordinary derivative by the
covariant derivative and the connection. For the second estimate,
differentiate the whole first derivative endomorphism, then use
the connection correction on each of its two slots.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed}
local notation "ε" => D.d.η.toReal
variable (r : Bounds.Regular D.g u) (w : Sphere)
local notation "M" => r.cartesian
local notation "V" => r.N w
local notation "Y" => r.cartesian.nabla V
local notation "F" => firstLength M V
local notation "Z" => secondLength M V
local notation "L" => Low.symbolLength D.g
local notation "T" => Low.symbols D.g

theorem unit_norm (x : Ambient) : ‖V x‖ ≤ 2 := by
  refine (LapseCoefficients.euclidean ((Annulus.Auxiliary.elliptic D).bounds x) _).trans_eq ?_
  have hu : form (D.g x) (V x) (V x) = 1 := (r.phase w).unit (mem_univ x)
  rw [length,hu,Real.sqrt_one,mul_one]

theorem first_axis (x : Ambient) (i : Fin 3) :
    ‖fderiv ℝ V x (axis i)‖ ≤ 12 * F x + 18 * L x := by
  have hh := first_at («M» := r.cartesian) (mem_univ x) ((Annulus.Auxiliary.elliptic D).bounds x) V (axis i)
  rw [Sobolev.norm_axis,mul_one] at hh
  have hp : 0 ≤ L x := norm_nonneg _
  rw [show fderiv ℝ V x (axis i) = Y x (axis i) - r.cartesian.Γ x (axis i) (V x) by
    rw [Double.Metric.nabla_apply,add_sub_cancel_right]]
  exact (norm_sub_le ..).trans (add_le_add hh ((gamma r x i _).trans
    ((mul_le_mul_of_nonneg_left (unit_norm r w x) (by positivity)).trans_eq (by ring))))

theorem partial_bound (x : Ambient) : ‖classicalGradient V x‖ ≤ 54 * (F x + L x) := by
  have hh : 0 ≤ F x := Real.sqrt_nonneg _
  exact (sum3 _ (first_axis r w x)).trans (by linarith)

theorem second_formula (x : Ambient) (a i : Fin 3) :
    classicalGradient (classicalGradient V) x a i =
      second M V x (axis a) (axis i) - r.cartesian.Γ x (axis a) (Y x (axis i)) +
        Y x (r.cartesian.Γ x (axis a) (axis i)) -
      (r.cartesian.Γ x (axis i) (fderiv ℝ V x (axis a)) +
        fderiv ℝ r.cartesian.Γ x (axis a) (axis i) (V x)) := by
  let P := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => Ambient) i
  have hP : P ∘ classicalGradient V = fun y =>
      Y y (axis i) - r.cartesian.Γ y (axis i) (V y) := by
    funext y
    rw [Double.Metric.nabla_apply,add_sub_cancel_right]
    rfl
  change P (classicalGradient (classicalGradient V) x a) = _
  rw [← PhysicalTransfer.gradient_map (Cap.gradient_smooth (normal_smooth r w)),hP]
  have hI := hasFDerivAt_const (𝕜 := ℝ) (axis i) x
  have hy := ((nabla_smooth r w).differentiable (by simp) x).hasFDerivAt.clm_apply hI
  have hc := (((christ_smooth r).differentiable (by simp) x).hasFDerivAt.clm_apply hI).clm_apply
    ((normal_smooth r w).differentiable (by simp) x).hasFDerivAt
  refine (DFunLike.congr_fun (hy.sub hc).fderiv (axis a)).trans ?_
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,add_apply,
    sub_apply,zero_apply,map_zero,zero_add,second]
  abel

theorem second_axis (x : Ambient) (a i : Fin 3) :
    ‖classicalGradient (classicalGradient V) x a i‖ ≤
      324 * (Z x + ‖classicalGradient T x‖ + (F x + L x)^2) := by
  have hf : 0 ≤ F x := Real.sqrt_nonneg _
  have hz : 0 ≤ Z x := Real.sqrt_nonneg _
  have hl : 0 ≤ L x := norm_nonneg _
  have hh := (Annulus.Auxiliary.elliptic D).bounds x
  have h₂ := second_at («M» := r.cartesian) (mem_univ x) hh V (axis a) (axis i)
  have hy := first_at («M» := r.cartesian) (mem_univ x) hh V (axis i)
  have hγ := gamma r x a (axis i)
  rw [Sobolev.norm_axis,Sobolev.norm_axis,mul_one,mul_one] at h₂
  rw [Sobolev.norm_axis,mul_one] at hy hγ
  have h₃ := (gamma r x a (Y x (axis i))).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have h₄ := (first_at («M» := r.cartesian) (mem_univ x) hh V (r.cartesian.Γ x (axis a) (axis i))).trans
    (mul_le_mul_of_nonneg_left hγ (by positivity))
  have h₅ := (gamma r x i _).trans (mul_le_mul_of_nonneg_left (first_axis r w x a) (by positivity))
  have h₆ := (gamma_deriv r x a i _).trans (mul_le_mul_of_nonneg_left (unit_norm r w x) (by positivity))
  rw [second_formula r w]
  refine (norm_sub_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add ((norm_sub_le ..).trans (add_le_add h₂ h₃)) h₄))
      ((norm_add_le ..).trans (add_le_add h₅ h₆))).trans ?_)
  nlinarith only [hz,norm_nonneg (classicalGradient T x),sq_nonneg (F x),
    mul_nonneg hf hl,sq_nonneg (L x)]

theorem twice_partial (x : Ambient) :
    ‖classicalGradient (classicalGradient V) x‖ ≤
      2916 * (Z x + ‖classicalGradient T x‖ + (F x + L x)^2) := by
  let B := 324 * (Z x + ‖classicalGradient T x‖ + (F x + L x)^2)
  exact (sum3 _ (B := 3 * B) (fun i => sum3 _ (second_axis r w x i))).trans_eq (by unfold B; ring)

end Curvature.Initial.SelectedCartesian
