import Curvature.Initial.RowFields.Metric

/-!
# Scalar norms for the logarithmic lapse and symbol components

Spatial differentiation removes the background of each symbol. Complex
conjugation changes the sign of the imaginary derivatives and leaves
their lengths unchanged. No division by the symbol size is needed.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.RowFields
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open StructuredSymbol (Pair)
open Rows (Side Kind Low High)
open Rows.Side Rows.Kind
open Sobolev (classicalGradient axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open StructuredSymbol (gradientSize Symbol S3)
open DiagonalCaps (Geometry)

structure Scalar (P : Pair) (w : Sphere) (f : Ambient → ℝ) (W : ℝ) : Prop where
  two : eLpNorm (P.G.gradLength f) 2 volume ≤ ENNReal.ofReal (2*P.C₁*W)
  four : eLpNorm (P.G.gradLength f) 4 volume ≤ ENNReal.ofReal (2*P.C₁*W)
  mixed : eLpNorm ((P.G.phase w).realSize f) 2 volume ≤ ENNReal.ofReal (2*P.C₁*W)
  trace : P.G.traceSup w (P.G.gradLength f) ≤ ENNReal.ofReal (2*P.C₁*W)

variable (P : Pair)

theorem logA (w : Sphere) : Scalar P w (P.G.logA w) P.ε := by
  have ha := (P.g4 w)
  have hb : eLpNorm (P.G.gradLength (P.G.logA w)) 2 P.G.volumeG +
      eLpNorm (P.G.gradLength (P.G.logA w)) 4 P.G.volumeG ≤ ENNReal.ofReal (P.C₁ * P.ε) :=
    le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans ha)))
  exact ⟨convert_norm P (Or.inl rfl) (le_self_add.trans hb),
    convert_norm P (Or.inr rfl) (le_add_self.trans hb),
    convert_norm P (Or.inl rfl) (le_self_add.trans (le_self_add.trans
      (le_self_add.trans (P.g3 w)))),
    (P.g5 w).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans P.C₁_ge) (by norm_num)) P.ε_pos.le))⟩

private theorem gradient_neg {f v : Ambient → ℝ}
    (h : fderiv ℝ f = fderiv ℝ v ∨ fderiv ℝ f = - fderiv ℝ v) (x : Ambient) :
    P.G.gradLength f x = P.G.gradLength v x := by
  unfold Geometry.gradLength Double.Metric.length Continuity.length
    Double.Metric.grad Chart.scalarGradient
  rcases h with h|h
  · rw [h]
  rw [h,Pi.neg_apply,map_neg,map_neg,map_neg,neg_apply,neg_neg]

private theorem hessian_neg {f v : Ambient → ℝ}
    (h : fderiv ℝ f = fderiv ℝ v ∨ fderiv ℝ f = - fderiv ℝ v) (x y z : Ambient) :
    ‖P.G.metric.hess f x y z‖ = ‖P.G.metric.hess v x y z‖ := by
  simp only [Double.Metric.hess,Chart.scalarHessian,Chart.oneFormD_apply]
  rcases h with h|h
  · rw [h]
  rw [h,fderiv_neg,Pi.neg_apply,neg_apply,neg_apply,neg_apply,neg_sub_neg,norm_sub_rev]

def part (j : Bool) (f : Ambient → ℂ) (x : Ambient) := if j then (f x).im else (f x).re

theorem part_gradient (j : Bool) (f : Ambient → ℂ) (x : Ambient) :
    P.G.gradLength (part j f) x ≤ gradientSize P.G.metric f x := by
  have hn (v : Ambient) : 0 ≤ P.G.metric.dot x v v :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (sq_nonneg ‖v‖)).trans (P.G.elliptic x v).1
  refine Real.sqrt_le_sqrt ?_
  cases j
  · exact le_add_of_nonneg_right (hn _)
  exact le_add_of_nonneg_left (hn _)

theorem part_hessian (j : Bool) (f : Ambient → ℂ) (x y z : Ambient) :
    ‖P.G.metric.hess (part j f) x y z‖ ≤ ‖P.G.metric.complexHessian f x y z‖ := by
  rw [Real.norm_eq_abs]
  cases j
  · exact Complex.abs_re_le_norm (P.G.metric.complexHessian f x y z)
  exact Complex.abs_im_le_norm (P.G.metric.complexHessian f x y z)

theorem part_mixed {j : Bool} {v : Ambient → ℂ} {f : Ambient → ℝ}
    (h : fderiv ℝ f = fderiv ℝ (part j v) ∨ fderiv ℝ f = - fderiv ℝ (part j v))
    (w : Sphere) (x : Ambient) :
    ‖(P.G.phase w).realSize f x‖ ≤ ‖(P.G.phase w).complexSize v x‖ := by
  obtain ⟨y,hy,he,_⟩ := (P.G.phase w).real_attained (mem_univ x) f
  obtain ⟨_,_,_,ha⟩ := (P.G.phase w).complex_attained (mem_univ x) v
  rw [← he,Real.norm_of_nonneg (norm_nonneg _),hessian_neg P h]
  exact (part_hessian P j v x y.1 y.2).trans ((ha y hy).trans (le_abs_self _))

theorem component {b : Symbol P.G.R₀} (hb : S3 P.G b P.E) {w : Sphere} {j : Bool}
    {f : Ambient → ℝ}
    (h : fderiv ℝ f = fderiv ℝ (part j (b.r w)) ∨ fderiv ℝ f = - fderiv ℝ (part j (b.r w))) :
    Scalar P w f P.E := by
  obtain ⟨_,_,ha⟩ := hb w
  have hg (x) : ‖P.G.gradLength f x‖ ≤ ‖gradientSize P.G.metric (b.r w) x‖ := by
    rw [gradient_neg P h,Real.norm_of_nonneg (show 0 ≤ P.G.gradLength _ x from Real.sqrt_nonneg _)]
    exact (part_gradient P _ _ _).trans (le_abs_self _)
  have hc : ENNReal.ofReal P.E ≤ ENNReal.ofReal (P.C₁ * P.E) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left P.nonneg P.C₁_ge)
  refine ⟨(eLpNorm_mono hg).trans (convert_norm P (Or.inl rfl) ?_),
    (eLpNorm_mono hg).trans (convert_norm P (Or.inr rfl) ?_),
    (eLpNorm_mono (part_mixed P h w)).trans (convert_norm P (Or.inl rfl) ?_),?_⟩
  · exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (ha.trans hc))))
  · exact le_add_self.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans (ha.trans hc))))
  · exact le_add_self.trans (le_self_add.trans (ha.trans hc))
  refine le_trans (b := StructuredSymbol.traceGradient P.G b w)
    (iSup_mono fun s => eLpNorm_mono fun y => hg y.val) ?_
  exact le_add_self.trans (le_self_add.trans (le_self_add.trans (ha.trans
    (hc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (zero_le_one.trans P.C₁_ge) (by norm_num)) P.nonneg))))))

theorem real (s : Side) (w : Sphere) :
    Scalar P w (fun x => (symbol P s w x).re) P.E := by
  cases s
  · refine component P P.S3_b (j := false) (.inl (funext fun x => ?_))
    simp [symbol,Symbol.value,fderiv_const_add]; rfl
  refine component P P.S3_c (j := false) (.inl (funext fun x => ?_))
  simp [symbol,Symbol.value,fderiv_const_add]; rfl

theorem imag (s : Side) (w : Sphere) :
    Scalar P w (fun x => (symbol P s w x).im) P.E := by
  cases s
  · refine component P P.S3_b (j := true) (.inl (funext fun x => ?_))
    simp [symbol,Symbol.value,fderiv_const_add]; rfl
  refine component P P.S3_c (j := true) (.inr (funext fun x => ?_))
  simp [symbol,Symbol.value,fderiv_const_add,fderiv_fun_neg]; rfl

end Curvature.Initial.RowFields
