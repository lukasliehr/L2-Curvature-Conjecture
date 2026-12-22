import Curvature.Initial.RowProjection.Projected

/-!
# Frozen increments of acceleration and tangential symbol rows

For `st:fd084-1:field-norms`, the negative acceleration is the
projected gradient of the logarithmic lapse. For complex symbols
take real and imaginary parts after removing the spatially constant
background. Apply the same trace estimate to both parts.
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

open RowFields (low)

variable (P : Pair) (i : Fin 3)
local notation "ν" => P.pair.left.center
local notation "K" => common P.C₁ P.caps.c
local notation "s" => P.caps.scale

theorem alpha_eq (w : Sphere) (x : Space) :
    low P .left (.alpha i) w x =
      -(component P (dual P i) w (slice (logPhase P) w) x : ℂ) := by
  have he := (P.G.phase w).tan_logA (mem_univ x) (raised P i x)
  rw [Double.Phase.tan_apply,(P.G.phase w).logA_fderiv (mem_univ x),
    P.G.metric.symmetric (mem_univ x) _ (raised P i x),pair_raised] at he
  exact (neg_neg _).symm.trans (congrArg Neg.neg he.symm)

theorem alpha {w : Sphere} (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (low P .left (.alpha i) w - low P .left (.alpha i) ν) ≤
      ENNReal.ofReal (cost P.C₁ P.Ctr P.caps.c * P.ε * √s) := by
  have hh := (log_family P).trace (dual P i) hw
  refine le_trans (le_of_eq ?_) (hh.trans (ENNReal.ofReal_le_ofReal ?_))
  · refine iSup_congr fun t => eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    simp only [Pi.sub_apply,alpha_eq,neg_sub_neg,norm_sub_rev,← Complex.ofReal_sub,Complex.norm_real]
  have hp := P.g6.positive
  have hK := common_nonneg P.C₁_ge P.caps.c
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)) P.ε_pos.le)
      (Real.sqrt_nonneg _)

theorem symbol_eq (j : Bool) (w : Sphere) (x : Space) :
    extract j (low P .left (.tangent i) w x) =
      component P (direct P i) w (slice (part P.b j) w) x :=
  value_derivative P P.b P.b_smooth j w x _

theorem tangent {w : Sphere} (hw : w ∈ P.pair.left.cap) :
    P.G.traceSup w (low P .left (.tangent i) w - low P .left (.tangent i) ν) ≤
      ENNReal.ofReal (cost P.C₁ P.Ctr P.caps.c * P.E * √s) := by
  let f := low P .left (.tangent i) w - low P .left (.tangent i) ν
  let b := fun j z => component P (direct P i) z (slice (part P.b j) z)
  let a := fun j => b j w - b j ν
  have hh (j) := symbol_family P P.b P.b_smooth P.S3_b j
  have hc (j) : Continuous (a j) :=
    ((hh j).bound (direct P i) w).smooth.continuous.sub
      ((hh j).bound (direct P i) ν).smooth.continuous
  have he (j) (x) : extract j (f x) = a j x := by
    unfold f
    rw [Pi.sub_apply,map_sub,symbol_eq,symbol_eq]
    rfl
  have hK := common_nonneg P.C₁_ge P.caps.c
  have hp := P.g6.positive
  have hE := P.nonneg
  have hn : 0 ≤ P.Ctr * K * P.E * √s := by positivity
  refine iSup_le fun t => ?_
  let g := fun j (x : P.G.level w t) => ‖a j x.val‖
  have hg (j) : Continuous (g j) := ((hc j).comp continuous_subtype_val).norm
  have ht (j) : eLpNorm (g j) 2 (P.G.area w t) ≤ ENNReal.ofReal (P.Ctr * K * P.E * √s) := by
    rw [show g j = fun x : P.G.level w t => ‖a j x.val‖ from rfl,eLpNorm_norm]
    exact (le_iSup (fun u => eLpNorm (fun x : P.G.level w u => a j x.val) 2
      (P.G.area w u)) t).trans ((hh j).trace (direct P i) hw)
  refine (eLpNorm_mono_real (g := g false + g true) fun x => ?_).trans
    ((eLpNorm_add_le (hg false).aestronglyMeasurable (hg true).aestronglyMeasurable
      (by norm_num)).trans ((add_le_add (ht false) (ht true)).trans_eq ?_))
  · change ‖f x.val‖ ≤ ‖a false x.val‖ + ‖a true x.val‖
    rw [← he,← he,Real.norm_eq_abs,Real.norm_eq_abs]
    exact Complex.norm_le_abs_re_add_abs_im _
  rw [← ENNReal.ofReal_add hn hn,cost]
  congr 1
  ring

end Curvature.Initial.RowProjection
