import Curvature.Initial.RowProjection.Probe
import Curvature.Initial.RowRegular.Geometry

/-!
# Differentiating a projected scalar component

Pair the scalar differential with a projected vector. Its derivative
uses a Hessian entry with tangent second argument and two first
derivatives of the normal, one from each side of the projection.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real ContDiff Topology Manifold Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowProjection
open Angular (Sphere Space planeAt)
open AngularChain (d)
open CapArea (frame)
open Sobolev (Gradient axis classicalGradient)
open StructuredSymbol (Pair)
open DiagonalCaps (Geometry H1real)
open RowFields (lower upper unit projection axis_le grad_pair)
open ForcedStrip.Low (symbolLength symbols)
open ForcedStrip.VectorTrace.Elliptic (form_le)
open SelectedCartesian (sum3 on_axes)
open Double (Metric Phase)
local notation "J" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)
local notation "M" => P.G.metric
local notation "Γ" => symbolLength P.G.g
variable (q : Probe P) (w : Sphere) (f : Space → ℝ)
local notation "p" => P.G.phase w
local notation "N" => P.G.N w
local notation "T" => P.G.nablaNLength w
local notation "B" => P.G.gradLength f

def component (x : Space) := fderiv ℝ f x ((p).project x (q.Y x))

def mixedEntry (i : Fin 3) (x : Space) :=
  P.G.metric.hess f x (axis i) ((p).project x (q.Y x))

theorem component_bound (x : Space) :
    ‖component P q w f x‖ ≤ 2 * B x := by
  rw [component,Real.norm_eq_abs,mul_comm]
  exact (grad_pair P f x _).trans (mul_le_mul_of_nonneg_left
    ((projection P w x _).trans (q.length x)) (Real.sqrt_nonneg _))

theorem mixed_entry_bound (i : Fin 3) (x : Space) :
    ‖mixedEntry P q w f i x‖ ≤ 4 * ‖(p).realSize f x‖ := by
  have hh := (p).project_mem (mem_univ x) (q.Y x)
  rw [mixedEntry,Real.norm_eq_abs,Real.norm_of_nonneg (RowFields.real_nonneg P w f x)]
  refine (RowFields.hessian_le P w f x (axis i) _ hh).trans ?_
  have hn := RowFields.real_nonneg P w f x
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (axis_le P x i) hn)
    ((projection P w x _).trans (q.length x)) (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

theorem dot_bound (x v z : Space) :
    |P.G.metric.dot x v z| ≤ P.G.metric.length x v * P.G.metric.length x z :=
  form_le (P.G.positive x) _ _

theorem normal_derivative (x : Space) (i : Fin 3) :
    P.G.metric.length x (P.G.metric.nabla N x (axis i)) ≤ 24 * T x := by
  have hh := SelectedCartesian.first_at («M» := P.G.metric)
    (mem_univ x) (P.G.elliptic x) N (axis i)
  rw [Sobolev.norm_axis,mul_one] at hh
  exact (upper P x _).trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans_eq
    (by change 2 * (12 * T x) = _; ring))

variable (hf : ContDiff ℝ (∞:ℕ∞ω) f)
include hf

theorem component_derivative (x : Space) (i : Fin 3) :
    fderiv ℝ (component P q w f) x (axis i) =
      mixedEntry P q w f i x +
      (fderiv ℝ f x ((p).project x (P.G.metric.nabla q.Y x (axis i))) -
        P.G.metric.dot x (P.G.metric.nabla N x (axis i)) (q.Y x) * fderiv ℝ f x (N x) -
        P.G.metric.dot x (N x) (q.Y x) * fderiv ℝ f x (P.G.metric.nabla N x (axis i))) := by
  have hy := q.smooth.differentiable (by simp) x
  have hv := (((p).project_regular.contDiffAt (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt
    (by norm_num)).clm_apply hy
  have he := P.G.metric.hessian_apply
    (hf.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hv (axis i)
  rw [(p).nabla_project (mem_univ x) hy,map_sub,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem derivative_bound (x : Space) (i : Fin 3) :
    ‖classicalGradient (component P q w f) x i‖ ≤ ‖mixedEntry P q w f i x‖ +
      (18 * Γ x + 96 * T x) * B x := by
  let U := P.G.metric.nabla N x (axis i)
  have hg : 0 ≤ B x := Real.sqrt_nonneg _
  have hn : 0 ≤ T x := Real.sqrt_nonneg _
  have h₁ := (grad_pair P f x _).trans (mul_le_mul_of_nonneg_left
    ((projection P w x _).trans (q.derivative x i)) hg)
  have h₂ : |P.G.metric.dot x U (q.Y x)| ≤ 24 * T x * 2 :=
    (dot_bound P x U _).trans
      (mul_le_mul (normal_derivative P w x i) (q.length x) (Real.sqrt_nonneg _) (by positivity))
  have h₃ : |fderiv ℝ f x (N x)| ≤ B x := by
    refine (grad_pair P f x _).trans_eq ?_
    rw [unit,mul_one]
  have h₄ : |P.G.metric.dot x (N x) (q.Y x)| ≤ 2 := by
    refine (dot_bound P x _ _).trans ?_
    rw [unit,one_mul]
    exact q.length x
  have h₅ := (grad_pair P f x U).trans
    (mul_le_mul_of_nonneg_left (normal_derivative P w x i) hg)
  change ‖fderiv ℝ (component P q w f) x (axis i)‖ ≤ _
  rw [component_derivative P q w f hf,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  have hx := mul_le_mul h₂ h₃ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hx
  exact (add_le_add ((abs_sub ..).trans (add_le_add h₁ hx))
    (mul_le_mul h₄ h₅ (abs_nonneg _) (by norm_num))).trans_eq (by ring)

end Curvature.Initial.RowProjection
