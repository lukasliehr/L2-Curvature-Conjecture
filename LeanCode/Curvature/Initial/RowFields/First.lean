import Curvature.Initial.RowFields.Scalar
import Curvature.Initial.DiagonalNormal

/-!
# Scalar first, normal and second rows

Only the second slot in the Hessian is projected. Taking real and
imaginary components before estimating permits one proof for both
conjugation conventions and for the real logarithmic lapse.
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

variable (P : Pair)

theorem zero_scalar (w : Sphere) : Scalar P w (fun _ => 0) P.ε := by
  have he : P.G.gradLength (fun _ => 0) = fun _ => 0 := by
    funext x
    simp [DiagonalCaps.Geometry.gradLength,Double.Metric.length,Continuity.length,
      Double.Metric.grad,Chart.scalarGradient]
  have hs : (P.G.phase w).realSize (fun _ => 0) = fun _ => 0 := by
    funext x
    obtain ⟨_,_,hh,_⟩ := (P.G.phase w).real_attained (mem_univ x) (fun _ => 0)
    rw [← hh]
    simp [Double.Metric.hess,Chart.scalarHessian,Chart.oneFormD_apply]
  constructor <;> simp [he,hs,DiagonalCaps.Geometry.traceSup]

theorem component_scalar (s : Side) (k : Kind) (w : Sphere) (j : Bool) :
    Scalar P w (part j (scalar P s k w)) (weight P k) := by
  cases k <;> cases j
  · exact logA P w
  · exact zero_scalar P w
  · exact real P s w
  · exact imag P s w

theorem scalar_diff (s : Side) (k : Kind) (w : Sphere) :
    Differentiable ℝ (scalar P s k w) := by
  cases k with
  | geo =>
    exact Complex.ofRealCLM.differentiable.comp
      ((SelectedLog.log_smooth (regular P) w).differentiable (by norm_num))
  | sym =>
    cases s
    · exact (P.b.value_spatial w).differentiable (by norm_num)
    exact Complex.conjCLE.differentiable.comp ((P.c.value_spatial w).differentiable (by norm_num))

theorem differential (s : Side) (k : Kind) (w : Sphere) (x v : Ambient) (j : Bool) :
    part j (fun y => fderiv ℝ (scalar P s k w) y v) x =
      fderiv ℝ (part j (scalar P s k w)) x v := by
  have hf := (scalar_diff P s k w x).hasFDerivAt
  cases j
  · exact (DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x hf).fderiv v).symm
  exact (DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x hf).fderiv v).symm

theorem complex_sum {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q) {f : α → ℂ}
    (hf : Continuous f) {W : ℝ} (hw : 0 ≤ W)
    (hr : eLpNorm (fun x => (f x).re) q μ ≤ ENNReal.ofReal W)
    (hi : eLpNorm (fun x => (f x).im) q μ ≤ ENNReal.ofReal W) :
    eLpNorm f q μ ≤ ENNReal.ofReal (W+W) := by
  rw [ENNReal.ofReal_add hw hw]
  have h := eLpNorm_add_le (μ := μ) (Complex.continuous_re.comp hf).norm.aestronglyMeasurable
    (Complex.continuous_im.comp hf).norm.aestronglyMeasurable hq
  rw [eLpNorm_norm,eLpNorm_norm] at h
  refine le_trans (eLpNorm_mono ?_) (h.trans (add_le_add hr hi))
  intro x
  rw [Pi.add_apply,Real.norm_of_nonneg (by positivity)]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem combined {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ : Measure α} {q : ℝ≥0∞} (hq : 1 ≤ q) {f : Ambient → ℂ} (hf : Continuous f)
    {v : α → Ambient} (hv : Continuous v) {W : ℝ} (hw : 0 ≤ W)
    (h : ∀ j, eLpNorm (fun y => part j f (v y)) q μ ≤ ENNReal.ofReal (4 * P.C₁ * W)) :
    eLpNorm (fun y => f (v y)) q μ ≤ ENNReal.ofReal (8*P.C₁*W) := by
  have hc := zero_le_one.trans P.C₁_ge
  refine (complex_sum hq (hf.comp hv) (by positivity : 0 ≤ 4 * P.C₁ * W)
    (h false) (h true)).trans_eq ?_
  congr 1
  ring

theorem first_estimate {f : Ambient → ℂ} {W : ℝ} (w : Sphere) (hf : Continuous f)
    (hw : 0 ≤ W) {g : Bool → Ambient → ℝ}
    (hg : ∀ j, Scalar P w (g j) W)
    (he : ∀ x j, |part j f x| ≤ 2 * P.G.gradLength (g j) x) :
    FirstBound P w f (8*P.C₁*W) := by
  have h {α : Type} [MeasurableSpace α] {μ : Measure α} {q : ℝ≥0∞}
      (v : α → Ambient) (j : Bool)
      (hm : eLpNorm (fun y => P.G.gradLength (g j) (v y)) q μ ≤ ENNReal.ofReal (2*P.C₁*W)) :
      eLpNorm (fun y => part j f (v y)) q μ ≤ ENNReal.ofReal (4*P.C₁*W) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun y => part j f (v y))
      (g := fun y => P.G.gradLength (g j) (v y)) (c := 2) ?_ q).trans
      ((mul_le_mul_right hm _).trans_eq ?_)
    · filter_upwards with y
      exact (he (v y) j).trans (mul_le_mul_of_nonneg_left
        (le_abs_self (P.G.gradLength (g j) (v y))) (by norm_num))
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  refine ⟨combined P (f := f) (μ := volume) (v := id) (by norm_num : (1:ℝ≥0∞) ≤ 4)
    hf continuous_id hw (fun j => h (μ := volume) (q := 4) id j (hg j).four),?_⟩
  refine iSup_le fun s => ?_
  refine combined P (α := ↥(P.G.level w s)) (f := f) (μ := P.G.area w s) (v := Subtype.val)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) hf continuous_subtype_val hw fun j => ?_
  exact h (μ := P.G.area w s) (q := 2) Subtype.val j
    ((le_iSup (fun t => eLpNorm (fun y : P.G.level w t => P.G.gradLength (g j) y.val)
      2 (P.G.area w t)) s).trans (hg j).trace)

theorem along (s : Side) (k : Kind) (w : Sphere) (v : Ambient → Ambient)
    (hv : ∀ x, P.G.metric.length x (v x) ≤ 2)
    (hf : Continuous (fun x => fderiv ℝ (scalar P s k w) x (v x))) :
    FirstBound P w (fun x => fderiv ℝ (scalar P s k w) x (v x)) (8*P.C₁*weight P k) := by
  refine first_estimate P w hf (weight_nonneg P k) (component_scalar P s k w) ?_
  intro x j
  change |part j (fun y => fderiv ℝ (scalar P s k w) y (v x)) x| ≤ _
  rw [differential]
  refine (grad_pair P _ _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hv x) (Real.sqrt_nonneg _)

theorem alpha (s : Side) (w : Sphere) (i : Fin 3)
    (hf : Continuous (low P s (.alpha i) w)) :
    FirstBound P w (low P s (.alpha i) w) (8*P.C₁*P.ε) := by
  refine first_estimate P w hf P.ε_pos.le (g := fun _ => P.G.logA w) (fun _ => logA P w) ?_
  intro x j
  cases j
  · change |P.G.alpha w x i| ≤ _
    rw [DiagonalCaps.Geometry.alpha,Double.Phase.alpha_eq _ (mem_univ x)]
    refine (PiLp.norm_apply_le (-((P.G.phase w).leafGrad (P.G.phase w).logA x)) i).trans ?_
    rw [norm_neg]
    exact (lower P x _).trans (mul_le_mul_of_nonneg_left (projection P w x _) (by norm_num))
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem second (s : Side) (k : Kind) (w : Sphere) (i j : Fin 3)
    (hf : Continuous (high P s (.hessian k i j) w)) :
    eLpNorm (high P s (.hessian k i j) w) 2 volume ≤ ENNReal.ofReal (16*P.C₁*weight P k) := by
  have hc := zero_le_one.trans P.C₁_ge
  have hw := weight_nonneg P k
  have h (a : Bool) :
      eLpNorm (part a (high P s (.hessian k i j) w)) 2 volume ≤
        ENNReal.ofReal (8*P.C₁*weight P k) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 4) ?_ 2).trans
      ((mul_le_mul_right (component_scalar P s k w a).mixed _).trans_eq ?_)
    · filter_upwards with x
      let f := part a (scalar P s k w)
      have he := hessian_le P w f x (axis i) _ ((P.G.phase w).project_mem (mem_univ x) (axis j))
      have hh := real_nonneg P w f x
      have ha := mul_le_mul (axis_le P x i) (projected_axis P w x j) (Real.sqrt_nonneg _)
        (by norm_num : (0:ℝ) ≤ 2)
      rw [mul_assoc] at he
      have hb := he.trans (mul_le_mul_of_nonneg_left ha hh)
      have h' : |P.G.metric.hess f x (axis i) ((P.G.phase w).project x (axis j))| ≤
          4 * ‖(P.G.phase w).realSize f x‖ := by
        rw [Real.norm_of_nonneg hh]
        exact hb.trans_eq (by ring)
      cases a <;> exact h'
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    congr 1
    ring
  refine (complex_sum (by norm_num) hf (by positivity : 0 ≤ 8*P.C₁*weight P k)
    (h false) (h true)).trans_eq ?_
  congr 1
  ring

end Curvature.Initial.RowFields
