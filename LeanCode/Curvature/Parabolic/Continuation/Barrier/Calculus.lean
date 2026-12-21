import Curvature.Parabolic.Continuation.Barrier.Basic

/-!
# First and second coordinates for the comparison argument

Lemma `st:zero-strip:barrier`. The two differentiations here are
classical, including on each boundary slice.
-/

open Filter Metric Set
open scoped Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Continuation.Barrier
open Sobolev (axis)
open Graph (Plane Label hessian)

def partialAt (i : Fin 2) (f : Plane → ℝ) (y : Plane) := fderiv ℝ f y (axis i)

variable {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)

theorem partial_smooth (hu : ContDiff ℝ 2 u) (j : Fin 2) :
    ContDiff ℝ 1 (partialAt j u) :=
  (hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiff_const

theorem partial_add (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin 2) :
    partialAt i (fun x => u x + v x) = fun x => partialAt i u x + partialAt i v x := by
  funext x
  simp only [partialAt,fderiv_fun_add (hu x) (hv x),add_apply]

theorem partial_sub (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (i : Fin 2) :
    partialAt i (fun x => u x - v x) = fun x => partialAt i u x - partialAt i v x := by
  funext x
  simp only [partialAt,fderiv_fun_sub (hu x) (hv x),sub_apply]

theorem partial_scale (hu : Differentiable ℝ u) (r : ℝ) (i : Fin 2) :
    partialAt i (fun x => r * u x) = fun x => r * partialAt i u x := by
  funext x
  change fderiv ℝ (fun y => r • u y) x (axis i) = _
  rw [fderiv_fun_const_smul (hu x)]
  rfl

theorem hessian_entry {w : Label → ℝ} {t : ℝ}
    (hw : ContDiff ℝ 2 (fun y => w (t,y))) (y : Plane) (i j : Fin 2) :
    hessian w (t,y) i j = partialAt i (partialAt j (fun z => w (t,z))) y := by
  have he : (fun z => Graph.spatial j w (t,z)) = partialAt j (fun z => w (t,z)) :=
    funext fun z => (hw.differentiable (by simp) z).lineDeriv_eq_fderiv
  change lineDeriv ℝ (fun z => Graph.spatial j w (t,z)) y (axis i) = _
  rw [he]
  exact ((partial_smooth hw j).differentiable one_ne_zero y).lineDeriv_eq_fderiv

theorem slope_entry {w : Label → ℝ} {t : ℝ}
    (hw : ContDiff ℝ 2 (fun y => w (t,y))) (y : Plane) (i : Fin 2) :
    Graph.slope w (t,y) i = partialAt i (fun z => w (t,z)) y :=
  (hw.differentiable (by simp) y).lineDeriv_eq_fderiv

include hu hv in
theorem double_sub_scale (c : ℝ) (i j : Fin 2) :
    partialAt i (partialAt j (fun x => c * u x - v x)) =
      fun x => c * partialAt i (partialAt j u) x - partialAt i (partialAt j v) x := by
  have hd := hu.differentiable (by simp)
  have he := (partial_smooth hu j).differentiable one_ne_zero
  rw [partial_sub (hd.const_mul c) (hv.differentiable (by simp)),partial_scale hd,
    partial_sub (he.const_mul c) ((partial_smooth hv j).differentiable one_ne_zero),
    partial_scale he]

include hu hv in
theorem double_combination (c d : ℝ) (i j : Fin 2) :
    partialAt i (partialAt j (fun x => c * u x + d * v x)) =
      fun x => c * partialAt i (partialAt j u) x + d * partialAt i (partialAt j v) x := by
  have hu' := hu.differentiable (by simp)
  have hv' := hv.differentiable (by simp)
  have hu'' := (partial_smooth hu j).differentiable one_ne_zero
  have hv'' := (partial_smooth hv j).differentiable one_ne_zero
  rw [partial_add (hu'.const_mul c) (hv'.const_mul d),partial_scale hu',partial_scale hv',
    partial_add (hu''.const_mul c) (hv''.const_mul d),partial_scale hu'',partial_scale hv'']

end Curvature.Parabolic.Continuation.Barrier
