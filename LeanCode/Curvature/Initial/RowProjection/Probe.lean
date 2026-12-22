import Curvature.Initial.RowFields.Metric
import Curvature.Initial.SelectedCartesian.Frame
import Curvature.Initial.Rows.Projected
import Curvature.Initial.AngularIncrement

/-!
# Constant vectors and raised Cartesian covectors

For the tangential symbol use a Cartesian axis. For the acceleration
component use the vector metrically dual to the coordinate functional.
In the latter case metric compatibility controls its covariant derivative
by the same connection array, without differentiating matrix entries.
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

structure Probe (P : Pair) where
  Y : Space → Space
  smooth : ContDiff ℝ ∞ Y
  length : ∀ x, P.G.metric.length x (Y x) ≤ 2
  derivative : ∀ x i, P.G.metric.length x (P.G.metric.nabla Y x (axis i)) ≤
    18 * symbolLength P.G.g x

theorem christ_le (x : Space) (i : Fin 3) (v : Space) :
    ‖P.G.metric.Γ x (axis i) v‖ ≤ 9 * Γ x * ‖v‖ := by
  refine (on_axes (P.G.metric.Γ x (axis i)) (B := 3 * Γ x) (fun j => ?_) v).trans_eq (by ring)
  refine sum3 _ (fun k => ?_)
  have he : P.G.metric.Γ x (axis i) (axis j) k = symbols P.G.g x (k,i,j) :=
    (RicciCoordinates.Γ_chart P.G.metric.metric₂ P.metric_smooth.contDiffOn
      (mem_univ x) k i j).symm
  rw [he]
  exact PiLp.norm_apply_le (symbols P.G.g x) (k,i,j)

def direct (j : Fin 3) : Probe P where
  Y _ := axis j
  smooth := contDiff_const
  length x := axis_le P x j
  derivative x i := by
    rw [Double.Metric.nabla_apply,fderiv_const_apply,zero_apply,zero_add]
    refine (upper P x _).trans ((mul_le_mul_of_nonneg_left (christ_le P x i (axis j))
      (by norm_num)).trans_eq ?_)
    rw [Sobolev.norm_axis]
    ring

def raised (j : Fin 3) (x : Space) :=
  (P.G.metric.dot x).inverse (EuclideanSpace.proj j)

theorem raised_smooth (j : Fin 3) : ContDiff ℝ (∞:ℕ∞ω) (raised P j) := by
  have hd : ContDiff ℝ ∞ P.G.metric.dot :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular P.metric_smooth.contDiffOn)
  have hi : ContDiff ℝ (∞:ℕ∞ω) (fun x => (P.G.metric.dot x).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      (P.G.metric.invertible (mem_univ x)).contDiffAt_map_inverse.comp x hd.contDiffAt
  exact hi.clm_apply contDiff_const

theorem pair_raised (j : Fin 3) (x v : Space) :
    P.G.metric.dot x (raised P j x) v = v j :=
  DFunLike.congr_fun ((P.G.metric.invertible (mem_univ x)).self_apply_inverse
    (EuclideanSpace.proj j)) v

theorem dual_estimate (x v : Space) {B : ℝ} (hb : 0 ≤ B)
    (hh : ∀ t, |P.G.metric.dot x v t| ≤ B * ‖t‖) :
    P.G.metric.length x v ≤ 2 * B := by
  have hl : 0 ≤ P.G.metric.length x v := Real.sqrt_nonneg _
  rcases hl.eq_or_lt with he|he
  · exact he.symm.le.trans (by positivity)
  apply le_of_mul_le_mul_right _ he
  rw [← sq,Double.Metric.length,ForcedStrip.LapseMultipliers.length_sq (P.G.metric.positive x (mem_univ x))]
  refine (le_abs_self _).trans ((hh v).trans ?_)
  exact (mul_le_mul_of_nonneg_left (lower P x v) hb).trans_eq (by unfold Double.Metric.length; ring)

def dual (j : Fin 3) : Probe P where
  Y := raised P j
  smooth := raised_smooth P j
  length x := by
    refine (dual_estimate P x _ zero_le_one fun t => ?_).trans_eq (mul_one _)
    rw [one_mul,pair_raised]
    exact PiLp.norm_apply_le t j
  derivative x i := by
    have hp : 0 ≤ Γ x := norm_nonneg _
    refine (dual_estimate P x _ (B := 9 * Γ x) (by positivity) fun t => ?_).trans_eq (by ring)
    have hh := P.G.metric.vector_compatible (mem_univ x)
      ((raised_smooth P j).differentiable (by simp) x)
      (differentiableAt_const (𝕜 := ℝ) (x := x) t) (axis i)
    simp only [pair_raised,fderiv_const_apply,zero_apply] at hh
    rw [eq_neg_of_add_eq_zero_left hh.symm,abs_neg,Double.Metric.nabla_apply,fderiv_const_apply,zero_apply,zero_add]
    exact (PiLp.norm_apply_le _ j).trans (christ_le P x i t)

end Curvature.Initial.RowProjection
