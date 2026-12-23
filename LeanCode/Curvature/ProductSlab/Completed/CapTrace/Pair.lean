import Curvature.ProductSlab.Completed.CapGraph.Extension
import Curvature.ProductSlab.Completed.CapTrace.Leaf
import Curvature.Strichartz.Parametrix.Hypotheses

/-!
# The normalized cap pair

For `st:wave:cap-trace`. For an annular class f the pair is
`y_f = (2π)^{-3/2} ∫ e^{iλp}(1,-iσλ|d_xp|_g)f dξ` with integrand zero at the origin. If it is a
class of `Ḣ¹(dx) × L²(dx)` with finite extended norm D, then its smooth representatives have the
stated integrability by the Sobolev inequality for `ℂ³` and `ℂ`. All norms are homogeneous under
the factor `(2π)^{3/2}`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strichartz.CapTrace

open Angular (Space Sphere)
open Chart (Form)
open Initial.Differentiate (T normalization radial unit)
open Initial.EnergyComparison (D Dg E Eg)
open Parabolic.Graph (Field)
open ProductSlab (capFactor capFactor_pos)
open Restart.Completed (Energy arr arr₂ covariant_entry leafVolume length length₂)
open Restart.Completed.Background (hessian)
open RicciCoordinates (field)
open Sobolev (Gradient axis)

section Definitions

/-- The speed `|d_xp|_g` of a spatial phase. -/
def speed (g : Field) (p : Space × Sphere → ℝ) (z : Space × Sphere) : ℝ :=
  length (field g z.1) (fderiv ℝ (fun y => p (y,z.2)) z.1)

/-- The first component `(2π)^{-3/2} ∫ e^{iλp} f dξ` of `y_f`. -/
def position (p : Space × Sphere → ℝ) (f : Space → ℂ) : Space → ℂ := T p (fun _ => 1) f

/-- The second component `(2π)^{-3/2} ∫ e^{iλp}(-iσλ|d_xp|_g) f dξ` of `y_f`. -/
def velocity (g : Field) (σ : ℝ) (p : Space × Sphere → ℝ) (f : Space → ℂ) : Space → ℂ :=
  (-(Complex.I * σ)) • T p (fun z => (speed g p z : ℂ)) (radial f)

variable (g : Field) (σ : ℝ) (p : Space × Sphere → ℝ) (f : Space → ℂ) (x : Space)

theorem position_formula : position p f x = ((2 * Real.pi) ^ (-(3:ℝ)/2) : ℝ) •
    ∫ ξ, if ξ = 0 then 0 else
      Complex.exp (Complex.I * (‖ξ‖:ℂ) * (p (x,unit ξ) : ℂ)) * f ξ := by
  refine congrArg (normalization • ·) (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
  simp only [Initial.Differentiate.integrand,mul_one]

theorem velocity_formula : velocity g σ p f x = ((2 * Real.pi) ^ (-(3:ℝ)/2) : ℝ) •
    ∫ ξ, if ξ = 0 then 0 else Complex.exp (Complex.I * (‖ξ‖:ℂ) * (p (x,unit ξ) : ℂ)) *
      (-(Complex.I * σ * (‖ξ‖:ℂ) * (speed g p (x,unit ξ) : ℂ))) * f ξ := by
  change (-(Complex.I * σ)) • (normalization • ∫ ξ : Space,
    Initial.Differentiate.integrand p (fun z => (speed g p z : ℂ)) (radial f) x ξ) = _
  rw [smul_comm,← integral_smul]
  refine congrArg (normalization • ·) (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
  simp only [Initial.Differentiate.integrand,radial]
  split_ifs
  · rw [smul_zero]
  · rw [smul_eq_mul]
    ring

theorem factor_normalization : capFactor * normalization = 1 := by
  rw [capFactor,normalization,← Real.rpow_add (by positivity)]
  norm_num

/-- The pair `y_f` is the class y in `Ḣ¹(dx) × L²(dx)`, its energies are at most `C‖λf‖₂` and its
extended second norms at most `C‖λ²f‖₂`, both for the flat metric and for g. -/
structure CapBounded (C : ℝ≥0) (y : Energy) : Prop where
  position : (y.fst.value : Space → ℂ) =ᵐ[volume] position p f
  velocity : (y.snd : Space → ℂ) =ᵐ[volume] velocity g σ p f
  first : max (E y) (Eg g y) ≤ C * spectralNorm (radialPower 1 f)
  second : max (D y) (Dg g y) ≤ C * spectralNorm (radialPower 2 f)

end Definitions

section Scaling

variable {v : Space → ℂ} (hv : ContDiff ℝ ∞ v) (c : ℝ)

theorem length_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (B : Form Space)
    (U : Space →L[ℝ] F) : length B (c • U) = |c| * length B U := by
  have h : Restart.Completed.pair B (c • U) (c • U) = c ^ 2 * Restart.Completed.pair B U U := by
    simp only [Restart.Completed.pair,Finset.mul_sum,smul_apply,real_inner_smul_left,
      real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [length,h,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs,length]

theorem length₂_smul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (B : Form Space)
    (A : Space →L[ℝ] Space →L[ℝ] F) : length₂ B (c • A) = |c| * length₂ B A := by
  have h : Restart.Completed.pair₂ B (c • A) (c • A) = c ^ 2 * Restart.Completed.pair₂ B A A := by
    simp only [Restart.Completed.pair₂,Restart.Completed.pair,Finset.mul_sum,smul_apply,
      real_inner_smul_left,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [length₂,h,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq_eq_abs,length₂]

include hv

theorem fderiv_scaled : fderiv ℝ (c • v) = c • fderiv ℝ v :=
  funext fun x => fderiv_const_smul (hv.differentiable (by simp) x) c

theorem second_scaled : fderiv ℝ (fderiv ℝ (c • v)) = c • fderiv ℝ (fderiv ℝ v) := by
  rw [fderiv_scaled hv]
  exact funext fun x => fderiv_const_smul
    ((hv.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x) c

theorem hessian_scaled (G : Space → Form Space) (x : Space) :
    hessian G (c • v) x = c • hessian G v x := by
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  rw [hessian,covariant_entry,second_scaled hv,fderiv_scaled hv,hessian]
  simp only [Pi.smul_apply,smul_apply,covariant_entry,smul_sub]

end Scaling

end Curvature.Strichartz.CapTrace
