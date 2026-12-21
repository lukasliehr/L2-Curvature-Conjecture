import Curvature.Heat.Setting.Induced.Basic

/-!
# Metric compatibility of the cotangent connection

For `st:heat-b:setting` (5), the two terms in the derivative of
the cometric are exactly the corrections on the two old
covector slots. The Hermitian pairing is linear in its first
argument in the convention of the text.
-/

open Filter MeasureTheory Set Bundle Manifold
open scoped ENNReal Bundle ContDiff Topology Manifold ComplexConjugate
noncomputable section

namespace Curvature.Heat.Plane.BundleData

open Sobolev (axis)

variable (B : BundleData) {c : ℝ} (P : Comparable c)
    {z w : B.Form} {s : B.Section} {U : Set X}

private def factor (z w : B.Form) (j k : Fin 2) (x : X) :=
  ((P.matrix x)⁻¹ j k : ℂ) * inner ℂ (w x k) (z x j)

private theorem factor_smooth
    (hz : ∀ j, B.SmoothOn (fun y => z y j) U)
    (hw : ∀ j, B.SmoothOn (fun y => w y j) U) (j k : Fin 2) :
    ContDiffOn ℝ ∞ (B.factor P z w j k) U :=
  (Complex.ofRealCLM.contDiff.comp (P.inverse_smooth j k)).contDiffOn.mul
    (B.smooth_pair (hz j) (hw k))

theorem formPair_smooth
    (hz : ∀ j, B.SmoothOn (fun y => z y j) U)
    (hw : ∀ j, B.SmoothOn (fun y => w y j) U) :
    ContDiffOn ℝ ∞ (fun x => P.formPair x (z x) (w x)) U :=
  ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => B.factor_smooth P hz hw j k

private theorem factor_partial (ho : IsOpen U) {x : X} (hx : x ∈ U)
    (hz : ∀ j, B.SmoothOn (fun y => z y j) U)
    (hw : ∀ j, B.SmoothOn (fun y => w y j) U) (i j k : Fin 2) :
    fderiv ℝ (B.factor P z w j k) x (axis i) =
      ((P.matrix x)⁻¹ j k : ℂ) *
        (inner ℂ (w x k) (B.cov (fun y => z y j) x i) +
        inner ℂ (B.cov (fun y => w y k) x i) (z x j)) +
      (fderiv ℝ (fun y => (P.matrix y)⁻¹ j k) x (axis i) : ℂ) * inner ℂ (w x k) (z x j) := by
  have ha := Complex.ofRealCLM.hasFDerivAt.comp x
    ((P.inverse_smooth j k).differentiable (by simp) x).hasFDerivAt
  have h := ((B.smooth_pair (hz j) (hw k)).contDiffAt (ho.mem_nhds hx)).differentiableAt
    (by simp)
  refine (DFunLike.congr_fun (ha.mul h.hasFDerivAt).fderiv (axis i)).trans ?_
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,Function.comp_apply,B.metric_rule ho hx (hz j) (hw k),cov]
  ring

theorem induced_metric_on (ho : IsOpen U) {x : X} (hx : x ∈ U)
    (hz : ∀ j, B.SmoothOn (fun y => z y j) U)
    (hw : ∀ j, B.SmoothOn (fun y => w y j) U) (i : Fin 2) :
    fderiv ℝ (fun y => P.formPair y (z y) (w y)) x (axis i) =
      P.formPair x (B.induced P z x i) (w x) + P.formPair x (z x) (B.induced P w x i) := by
  have hd (j k : Fin 2) (_ : k ∈ Finset.univ) : DifferentiableAt ℝ (B.factor P z w j k) x :=
    ((B.factor_smooth P hz hw j k).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have he (j : Fin 2) (_ : j ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => ∑ k, B.factor P z w j k y) x :=
    DifferentiableAt.fun_sum (hd j)
  change fderiv ℝ (fun y => ∑ j, ∑ k, B.factor P z w j k y) x (axis i) = _
  rw [fderiv_fun_sum he,sum_apply]
  simp_rw [fun j => fderiv_fun_sum (hd j),sum_apply,B.factor_partial P ho hx hz hw]
  simp only [P.inverse_partial,Comparable.formPair,induced,Fin.sum_univ_two,inner_sub_left,
    inner_sub_right,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_mul,
    P.inv_symm x 0 1]
  ring

theorem induced_metric (hz : B.FormSmooth z) (hw : B.FormSmooth w)
    (x : X) (i : Fin 2) :
    fderiv ℝ (fun y => P.formPair y (z y) (w y)) x (axis i) =
      P.formPair x (B.induced P z x i) (w x) + P.formPair x (z x) (B.induced P w x i) :=
  B.induced_metric_on P isOpen_univ (mem_univ _) hz hw i

end Curvature.Heat.Plane.BundleData
