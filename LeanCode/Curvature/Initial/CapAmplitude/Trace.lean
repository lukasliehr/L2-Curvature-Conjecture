import Curvature.Initial.CapAmplitude.Basic

/-!
# Own-leaf estimates for the differentiated amplitude

Use the logarithmic derivative of the positive lapse and the spatial
gradient of the symbol remainder. Each is evaluated on the fixed
transverse field. The derivative size may be zero.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapAmplitude
open Angular (Sphere Space)
open StructuredSymbol (Pair Symbol weighted gradientSize)
open DiagonalCaps (Geometry Side)
open RicciCoordinates (Mat)
open CapFactor (Data tangent amplitude tangent_smooth)
open RowFields (grad_pair)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

def traceCost (C₁ : ℝ) := 16 * C₁ + 32

theorem traceCost_pos {C₁ : ℝ} (hc : 1 ≤ C₁) : 0 < traceCost C₁ := by
  unfold traceCost
  positivity

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3} (h : Data P s t b D E K Cco cT A)

theorem lapse_derivative (P : Pair) (w : Sphere) (x v : Space) :
    fderiv ℝ (P.G.a w) x v =
      P.G.a w x * fderiv ℝ (P.G.logA w) x v := by
  change fderiv ℝ (P.G.phase w).a x v =
    (P.G.phase w).a x * fderiv ℝ (P.G.phase w).logA x v
  rw [(P.G.phase w).logA_derivative (mem_univ x),
    mul_inv_cancel_left₀ ((P.G.phase w).a_pos (mem_univ x)).ne']

include h

theorem lapse_point (w : Sphere) (x : Space) :
    ‖(fderiv ℝ (P.G.a w) x (tangent P s A x) : ℂ)‖ ≤
      16 * P.G.gradLength (P.G.logA w) x := by
  have hn : 0 ≤ P.G.gradLength (P.G.logA w) x := Real.sqrt_nonneg _
  have hb := (grad_pair P (P.G.logA w) x (tangent P s A x)).trans
    (mul_le_mul_of_nonneg_left (h.tangent_length x) hn)
  have hh : ‖(fderiv ℝ (P.G.logA w) x (tangent P s A x) : ℂ)‖ ≤
      P.G.gradLength (P.G.logA w) x * 8 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hb
  rw [lapse_derivative,Complex.ofReal_mul,norm_mul]
  exact (mul_le_mul (lapse_bound P x w) hh (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem remainder_point (w : Sphere) (x : Space) :
    ‖fderiv ℝ (b.r w) x (tangent P s A x)‖ ≤
      16 * gradientSize P.G.metric (b.r w) x := by
  have hd := (b.spatial w).differentiable (by norm_num) x
  have hn : 0 ≤ gradientSize P.G.metric (b.r w) x := Real.sqrt_nonneg _
  exact (gradient_bound P (f := b.r w) hd _).trans
    ((mul_le_mul_of_nonneg_left (h.tangent_length x) (by positivity)).trans_eq (by ring))

theorem pointwise (w : Sphere) (x : Space) :
    ‖amplitude P s b A (x,w)‖ ≤ 16 * D * P.G.gradLength (P.G.logA w) x +
      32 * gradientSize P.G.metric (b.r w) x := by
  have hd := zero_le_one.trans h.size
  rw [amplitude,weighted_derivative]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add
    ((mul_le_mul (h.value.value_le hd _) (lapse_point h w x) (norm_nonneg _) hd).trans_eq (by ring))
    ((mul_le_mul (lapse_bound P x w) (remainder_point h w x) (norm_nonneg _)
      (by norm_num)).trans_eq (by ring))

private theorem scalar_trace (w : Sphere) :
    P.G.traceSup w (gradientSize P.G.metric (b.r w)) ≤ ENNReal.ofReal D := by
  obtain ⟨_,_,he⟩ := h.derivative w
  exact le_add_self.trans (le_self_add.trans (le_self_add.trans
    (he.trans (ENNReal.ofReal_le_ofReal h.lower))))

omit h in
private theorem real_gradient {f : Space → ℝ} (P : Pair) (hf : ContDiff ℝ 2 f) :
    Continuous (P.G.metric.grad f) :=
  (contDiffOn_univ.mp P.G.metric.inverse_regular).continuous.clm_apply
    (hf.continuous_fderiv (by norm_num))

omit h in
theorem log_continuous (P : Pair) (w : Sphere) :
    Continuous (P.G.gradLength (P.G.logA w)) := by
  have hg := (contDiffOn_univ.mp P.G.metric.dot_regular).continuous
  have hv := real_gradient P (SelectedLog.log_smooth (RowFields.regular P) w)
  exact ((hg.clm_apply hv).clm_apply hv).sqrt

omit h in
theorem symbol_continuous (P : Pair) (b : Symbol P.G.R₀) (w : Sphere) :
    Continuous (gradientSize P.G.metric (b.r w)) := by
  have hg := (contDiffOn_univ.mp P.G.metric.dot_regular).continuous
  have hf (L : ℂ →L[ℝ] ℝ) :=
    real_gradient P (f := L ∘ b.r w) (L.contDiff.comp (b.spatial w))
  have hi := hf Complex.imCLM
  have hr := hf Complex.reCLM
  exact (((hg.clm_apply hr).clm_apply hr).add ((hg.clm_apply hi).clm_apply hi)).sqrt

theorem leaf (w : Sphere) (a : ℝ) :
    eLpNorm (fun x : P.G.level w a => amplitude P s b A (x.val,w)) 2 (P.G.area w a) ≤
      ENNReal.ofReal (traceCost P.C₁ * D) := by
  have hd := zero_le_one.trans h.size
  have hc := zero_le_one.trans P.C₁_ge
  let L : P.G.level w a → ℝ := fun x => P.G.gradLength (P.G.logA w) x.val
  let V : P.G.level w a → ℝ := fun x => gradientSize P.G.metric (b.r w) x.val
  have hl : Continuous L := (log_continuous P w).comp continuous_subtype_val
  have hv : Continuous V := (symbol_continuous P b w).comp continuous_subtype_val
  have hl' : eLpNorm L 2 (P.G.area w a) ≤ ENNReal.ofReal P.C₁ :=
    (le_iSup (fun t => eLpNorm (fun x : P.G.level w t =>
      P.G.gradLength (P.G.logA w) x.val) 2 (P.G.area w t)) a).trans
        ((P.g5 w).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc P.ε_le)))
  have hv' : eLpNorm V 2 (P.G.area w a) ≤ ENNReal.ofReal D :=
    (le_iSup (fun t => eLpNorm (fun x : P.G.level w t =>
      gradientSize P.G.metric (b.r w) x.val) 2 (P.G.area w t)) a).trans (scalar_trace h w)
  refine le_trans (b := eLpNorm ((16*D) • L + (32:ℝ) • V) 2 (P.G.area w a))
    (eLpNorm_mono fun x => (pointwise h w x.val).trans (le_abs_self _)) ?_
  refine (eLpNorm_add_le (hl.const_smul (16*D)).aestronglyMeasurable
    (hv.const_smul (32:ℝ)).aestronglyMeasurable (by norm_num)).trans ?_
  rw [eLpNorm_const_smul,eLpNorm_const_smul,
    Real.enorm_of_nonneg (by positivity : 0 ≤ 16 * D),
    Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 32)]
  refine (add_le_add (mul_le_mul_right hl' _) (mul_le_mul_right hv' _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  unfold traceCost
  congr 1
  ring

theorem trace_bound :
    s.traceNorm P.G (amplitude P s b A) ≤ ENNReal.ofReal (traceCost P.C₁ * D) :=
  iSup₂_le fun w _ => iSup_le (leaf h w)

end Curvature.Initial.CapAmplitude
