import Curvature.Initial.SelectedLog.Basic

/-!
# The projected Hessian of the log lapse

The rank-one term has projected first slot. Its Hilbert norm is
bounded by the square of the full gradient norm, by orthogonal
projection followed by the two frame resolutions.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedLog
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open ShellPointwise (gradLength)
open SelectedCartesian (da)
open Continuity (frame dV)
open Annulus.Defects (comparison)
open DiagonalCaps (H1real)
open ForcedStrip.VectorTrace.Elliptic (frame_sq form_le linear_le)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Inversion.Seed} (r : Bounds.Regular g u) (w : Sphere)
    {A B C η : ℝ}

local notation "M" => r.cartesian
local notation "p" => r.phase w
local notation "a" => r.a w
local notation "L" => Double.Phase.logA (r.phase w)
local notation "T" => gradLength r a

open ForcedStrip.LapseMultipliers (length_sq)
variable (x : Ambient)

theorem inv_mul (h : Ambient → ℝ) (hh : DifferentiableAt ℝ h x) (v : Ambient) :
    fderiv ℝ (fun y => (a y)⁻¹ * h y) x v =
      (a x)⁻¹ * fderiv ℝ h x v - (a x)⁻¹^2 * fderiv ℝ a x v * h x := by
  have ha := ((a_smooth r w).differentiable (by norm_num) x).hasFDerivAt
  have hi := (hasDerivAt_inv (a_pos r w x).ne').comp_hasFDerivAt x ha
  have he := DFunLike.congr_fun (hi.mul hh.hasFDerivAt).fderiv v
  refine he.trans ?_
  simp only [Function.comp_apply,add_apply,smul_apply,smul_eq_mul,← inv_pow]
  ring

theorem hessian (v z : Ambient) :
    r.cartesian.hess L x v z = (a x)⁻¹ * r.cartesian.hess a x v z -
      (a x)⁻¹^2 * fderiv ℝ a x v * fderiv ℝ a x z := by
  have hd := differentiableAt_const (𝕜 := ℝ) (x := x) z
  have hf : DifferentiableAt ℝ (fun y => fderiv ℝ a y z) x :=
    (((a_smooth r w).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply hd
  have he : (fun y => fderiv ℝ L y z) =
      fun y => (a y)⁻¹ * fderiv ℝ a y z :=
    funext fun y => (p).logA_derivative (mem_univ y) z
  have hh (f : Ambient → ℝ) (h : ContDiff ℝ 2 f) :=
    r.cartesian.hessian_apply (h.contDiffAt (x := x)) hd v
  rw [hh L (log_smooth r w),hh a (a_smooth r w),he,inv_mul r w x _ hf,
    (p).logA_derivative (mem_univ x)]
  ring

theorem projected_gradient (v : Ambient) :
    fderiv ℝ a x (r.project w x v) =
      form (g x) (r.project w x (r.cartesian.grad a x)) v := by
  change _ = r.cartesian.dot x ((p).project x (r.cartesian.grad a x)) v
  change fderiv ℝ a x ((p).project x v) = _
  rw [Double.Phase.project_apply,Double.Phase.project_apply,map_sub,map_smul,smul_eq_mul,
    map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,r.cartesian.gradient_pair (mem_univ x),
    r.cartesian.symmetric (mem_univ x) ((p).N x) (r.cartesian.grad a x), r.cartesian.gradient_pair (mem_univ x)]
  ring

theorem projection_sq (v : Ambient) :
    Continuity.length (g x) (r.project w x v)^2 ≤ Continuity.length (g x) v^2 := by
  rw [length_sq (r.metric.positive x),length_sq (r.metric.positive x)]
  have he : r.cartesian.dot x ((p).project x v) ((p).N x) = 0 :=
    ((p).mem_plane (mem_univ x) _).mp ((p).project_mem (mem_univ x) v)
  change r.cartesian.dot x ((p).project x v) ((p).project x v) ≤ r.cartesian.dot x v v
  conv_lhs => arg 2; rw [Double.Phase.project_apply]
  rw [map_sub,map_smul,smul_eq_mul,he,mul_zero,sub_zero,
    Double.Phase.project_apply,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  exact sub_le_self _ (mul_self_nonneg _)

def row (f : Ambient → ℝ) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun i => r.cartesian.hess f x (r.project w x (frame (g x) i.1)) (frame (g x) i.2)

def rankOne : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun i => fderiv ℝ a x (r.project w x (frame (g x) i.1)) *
    fderiv ℝ a x (frame (g x) i.2)

theorem norm_row (f : Ambient → ℝ) : ‖row r w x f‖ = mixed r w f x := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  rfl

theorem norm_rankOne : ‖rankOne r w x‖ ≤ T x ^ 2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  have he (v : Ambient) : fderiv ℝ a x v = form (g x) (r.cartesian.grad a x) v :=
    (r.cartesian.gradient_pair (mem_univ x) a v).symm
  simp only [rankOne,WithLp.ofLp_toLp,projected_gradient r w x,he,mul_pow,← Finset.mul_sum,
    ← Finset.sum_mul,frame_sq (r.metric.positive x)]
  rw [pow_two (T x ^ 2)]
  exact mul_le_mul_of_nonneg_right (projection_sq r w x _) (sq_nonneg _)

theorem row_log :
    row r w x L = (a x)⁻¹ • row r w x a - (a x)⁻¹^2 • rankOne r w x := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  simp only [row,rankOne,PiLp.sub_apply,PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul,
    hessian r w x,mul_assoc]

theorem mixed_le (ha : 1/2 ≤ a x) : mixed r w L x ≤ 2 * mixed r w a x + 4 * T x ^ 2 := by
  have hi := inv_le r w ha
  have hp := inv_pos.mpr (a_pos r w x)
  have he : (a x)⁻¹^2 ≤ 4 := (pow_le_pow_left₀ hp.le hi 2).trans_eq (by norm_num)
  rw [← norm_row,row_log]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (sq_nonneg _),
    norm_row]
  exact add_le_add (mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _))
    (mul_le_mul he (norm_rankOne r w x) (norm_nonneg _) (by norm_num))

end Curvature.Initial.SelectedLog
