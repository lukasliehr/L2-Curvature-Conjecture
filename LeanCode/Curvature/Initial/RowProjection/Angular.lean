import Curvature.Initial.RowProjection.Regular
import Curvature.Initial.RowRegular.Mixed

/-!
# Round derivative of the moving tangent projection

The normal derivative is controlled in every unit tangent direction
by its two orthonormal slots in (G2). The projection has two terms,
one from each occurrence of the unit normal.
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

open Coercivity (radial radial_unit)
open AngularIncrement (spatial angular)

theorem angular_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : Sphere} {e : planeAt w} (he : ‖e‖ = 1) (f : Sphere → E)
    {A : ℝ} (ha : ∀ i, ‖d f w (frame w i)‖ ≤ A) : ‖d f w e‖ ≤ 2*A := by
  let L := RoundCaps.differential f w
  change ‖L e‖ ≤ _
  rw [← (frame w).sum_repr e,map_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [map_smul,norm_smul]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (mul_le_of_le_one_left (norm_nonneg _)
      ((PiLp.norm_apply_le _ i).trans_eq (((frame w).repr.norm_map e).trans he))).trans
        (ha i)).trans_eq (by simp)

theorem gradient_pair (f : Space → ℝ) (x v : Space) :
    fderiv ℝ f x v = ⟪classicalGradient f x,v⟫ := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v]
  conv_rhs => rw [← Sobolev.sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul,inner_sum,real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => by
    simp [axis,EuclideanSpace.inner_single_right,classicalGradient]

variable (P : Pair)
local notation "M" => P.G.metric
local notation "Γ" => symbolLength P.G.g
variable (q : Probe P) (w : Sphere) (e : planeAt w) (he : ‖e‖ = 1) (x : Space)
local notation "N" => P.G.N w
local notation "p" => P.G.phase w

theorem gradient_le (f : Space → ℝ) :
    ‖classicalGradient f x‖ ≤ 2 * P.G.gradLength f x := by
  have hh : fderiv ℝ f x = innerSL ℝ (classicalGradient f x) :=
    ContinuousLinearMap.ext (gradient_pair f x)
  rw [← innerSL_apply_norm (𝕜 := ℝ),← hh]
  have hp : 0 ≤ P.G.gradLength f x := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  exact (grad_pair P f x v).trans ((mul_le_mul_of_nonneg_left (upper P x v) hp).trans_eq (by ring))

def projected (z : Space × Sphere) := (P.G.phase z.2).project z.1 (q.Y z.1)
def field (z : Space × Sphere) := P.G.N z.2 z.1

theorem projected_bound : ‖projected P q (x,w)‖ ≤ 4 := by
  refine (lower P x _).trans ((mul_le_mul_of_nonneg_left
    ((projection P w x _).trans (q.length x)) (by norm_num)).trans_eq (by norm_num))

theorem normal_bound : ‖N x‖ ≤ 2 :=
  (lower P x _).trans_eq (by rw [unit,mul_one])

theorem project_deriv :
    angular (projected P q) w e x =
      -(P.G.metric.dot x (N x) (q.Y x) • angular (field P) w e x +
        P.G.metric.dot x (angular (field P) w e x) (q.Y x) • N x) := by
  let f := (fun z => P.G.N z x) ∘ radial
  let L := (P.G.metric.dot x).flip (q.Y x)
  have hn : DifferentiableAt ℝ f w.val :=
    (AngularChain.extension (SelectedCartesian.angular_normal (RowFields.regular P) x w)).differentiableAt
      (by simp)
  have hh : (fun z => projected P q (x,z)) ∘ radial =
      (fun z => q.Y x - (L ∘ f) z • f z) := rfl
  change fderiv ℝ ((fun z => projected P q (x,z)) ∘ radial) w.val e.val = _
  rw [hh,fderiv_const_sub,fderiv_fun_smul (L.differentiableAt.comp w.val hn) hn,
    neg_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    (L.hasFDerivAt.comp w.val hn.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  have heq : f w.val = N x := by simp [f]
  rw [Function.comp_apply,heq]
  rfl

include he

theorem normal_angular : ‖angular (field P) w e x‖ ≤ 4 * P.C₁ := by
  refine (angular_frame he (fun z => P.G.N z x) (A := 2 * P.C₁) (fun i => ?_)).trans_eq (by ring)
  refine (lower P x _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans ?_ (RowRegular.pointwise P w x).2.2
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j =>
    P.G.metric.length x (d (fun z => P.G.N z x) w (frame w j))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem projected_angular : ‖angular (projected P q) w e x‖ ≤ 40 * P.C₁ := by
  have h := normal_angular P w e he x
  have hp := zero_le_one.trans P.C₁_ge
  have hh : |P.G.metric.dot x (N x) (q.Y x)| ≤ 2 := by
    refine (dot_bound P x _ _).trans ?_
    rw [unit,one_mul]
    exact q.length x
  have hv : |P.G.metric.dot x (angular (field P) w e x) (q.Y x)| ≤ 2 * (4 * P.C₁) * 2 :=
    (dot_bound P x _ _).trans (mul_le_mul ((upper P x _).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))) (q.length x) (Real.sqrt_nonneg _) (by positivity))
  rw [project_deriv,norm_neg]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul hh h (norm_nonneg _) (by norm_num))
    (mul_le_mul hv (normal_bound P w x) (norm_nonneg _) (by positivity))).trans_eq (by ring)

end Curvature.Initial.RowProjection
