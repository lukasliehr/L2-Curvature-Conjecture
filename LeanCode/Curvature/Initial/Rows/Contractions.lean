import Curvature.Initial.Rows.Symbols
import Curvature.Initial.Rows.Form

/-!
# Differentiating a form, its trace and its contractions

Lemmas `st:fd084-1:scalar-rows` and `st:fd084-1:symbol-rows`.
For a divided difference the two second forms use the same
central direction. Only the covariant derivative enters its trace.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Rows
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis)
open Side Kind

abbrev Bilinear := Chart.Form Ambient

theorem form_diff (s : Side) (b : Bool) (p : Point) :
    DifferentiableAt ℝ (p.form s b) p.x := by
  have hh (q : Double.Phase p.M) : DifferentiableAt ℝ q.theta p.x :=
    (q.theta_regular.contDiffAt (p.M.open_set.mem_nhds p.mem.1)).differentiableAt one_ne_zero
  cases b
  · exact hh _
  cases s
  · exact (((hh p.D.first).sub (hh p.center)).const_smul p.d⁻¹).neg
  · exact ((hh p.D.second).sub (hh p.center)).const_smul p.d⁻¹

theorem form_change (s : Side) (b : Bool) {u v w : Vector} (hu : V0 u) (hv : V0 v) (hw : V0 w) :
    Quadratic (fun p => Chart.formD p.M.dot (p.form s b) p.x (u p) (v p) (w p)) := by
  have he (p : Point) := p.M.formD_axes (p.form s b) p.x (u p) (v p) (w p)
  have hc (i j k : I) : Quadratic (fun p =>
      Chart.formD p.M.dot (p.form s b) p.x (axis i) (axis j) (axis k)) :=
    second s (.form b i j k)
  simp only [he]
  exact Quadratic.sum fun i => Quadratic.sum fun j => Quadratic.sum fun k =>
    (hc i j k).left (((hu i).mul (hv j)).mul (hw k))

namespace LinearOrderTerm

theorem trace (s : Side) (b : Bool) :
    LinearOrderTerm (fun a x => a.M.trace x (a.form s b x)) where
  diff p := by
    have hh := ((p.M.inverse_regular.contDiffAt (p.M.open_set.mem_nhds p.mem.1)).differentiableAt
      (by norm_num)).clm_comp (form_diff s b p)
    exact (Chart.traceL (E := Ambient)).differentiableAt.comp p.x hh
  value := (B1.form s b).trace
  change := by
    have he (p : Point) := p.M.trace_deriv p.mem.1 (form_diff s b p) (p.direction right p.x)
    exact (Quadratic.sum fun i => Quadratic.sum fun j =>
      (form_change s b (.direction right) (.axis i) (.axis j)).left (.var (.inverse i j))).congr
        fun p => (he p).symm

theorem eval (s : Side) (b : Bool) {v w : Family Ambient} (hv : Moving v) (hw : Moving w) :
    LinearOrderTerm (fun a x => a.form s b x (v a x) (w a x)) where
  diff p := ((form_diff s b p).clm_apply (hv.diff p)).clm_apply (hw.diff p)
  value := (B1.form s b).apply hv.value hw.value
  change := by
    refine (((form_change s b (.direction right) hv.value hw.value).add
      ((B1.form s b).apply_first hv.change hw.value)).add
        ((B1.form s b).apply_second hv.value hw.change)).congr fun p => ?_
    exact (p.M.form_deriv (form_diff s b p) (hv.diff p) (hw.diff p) _).symm

theorem eval_T {v w : Family Ambient} (hv : Moving v) (hw : Moving w) :
    LinearOrderTerm (fun a x => a.D.T a.d x (v a x) (w a x)) := by
  refine ((eval left true hv hw).add (eval right true hv hw)).congr fun p => ?_
  simp only [atPoint,p.T_split,add_apply]
  rfl

theorem trace_T : LinearOrderTerm (fun a x => a.M.trace x (a.D.T a.d x)) := by
  refine ((trace left true).add (trace right true)).congr fun p => ?_
  simp only [atPoint,p.T_split,Double.Metric.trace]
  rw [← map_add]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  rw [Double.Metric.raise,Double.Metric.raise,Double.Metric.raise,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  rw [add_apply,map_add]
  rfl

theorem of_complex {f : Family ℝ} (hd : ∀ p : Point, DifferentiableAt ℝ (f p.toInput) p.x)
    (h : Term 0 (fun a x => (f a x : ℂ))) : LinearOrderTerm f where
  diff := hd
  value := h.value
  change := h.change.congr fun p => DFunLike.congr_fun
    (Complex.ofRealCLM.hasFDerivAt.comp p.x (hd p).hasFDerivAt).fderiv (p.D.U₂ p.d p.x)

theorem alpha_dot (s : Side) {v : Family Ambient} (hv : Moving v) :
    LinearOrderTerm (fun a x => a.M.dot x ((a.phase s).alpha x) (v a x)) := by
  have ha (p : Point) : DifferentiableAt ℝ ((p.phase s).alpha) p.x :=
    ((p.phase s).alpha_regular.contDiffAt (p.M.open_set.mem_nhds p.mem.1)).differentiableAt
      one_ne_zero
  refine of_complex (fun p => ((p.M.dot_diff p.mem.1).clm_apply (ha p)).clm_apply (hv.diff p)) ?_
  refine ((Term.projected s geo hv).scale (.const (-1))).congr fun p => ?_
  simp only [atPoint,Input.scalar,(p.phase s).tan_logA p.mem.1,Complex.ofReal_neg,Complex.ofReal_one,
    neg_one_mul,neg_neg]

theorem log_first (s : Side) :
    LinearOrderTerm (fun a x => fderiv ℝ (a.phase s).logA x (a.D.U₁ a.d x)) := by
  refine of_complex (fun p => ?_) ((Term.scalar s geo).congr fun p =>
    (p.phase s).logA_fderiv p.mem.1 _)
  have hd := (p.phase s).logA_regular.contDiffAt (p.M.open_set.mem_nhds p.mem.1)
  exact ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (p.D.U₁_diff p.d p.mem)

end LinearOrderTerm

end Curvature.Initial.Rows
