import Curvature.Initial.EntireGraph.Basic
import Curvature.Initial.EntireGraph.Metric

/-!
# Pullback metric and scalar derivatives in an entire graph chart

For `st:fd062-3:graph`, lengths of covectors are dual to the
induced metric, using its closed unit ball. The scalar estimate
uses only the lower metric bound.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Initial.EntireGraph
open Parabolic.Graph (Plane Ambient Field gamma gamma_form gamma_positive)
open RicciCoordinates (Mat form field)
open Sobolev (axis classicalGradient)
open Local (rotate rotate_positive form_rotate iso)

def induced (Q : Mat 3) (g : Field) (f : Plane → ℝ) (y : Plane) :=
  gamma (rotate Q g (Parabolic.Graph.point y (f y))) (classicalGradient f y)

def rho (Q : Mat 3) (g : Field) (f : Plane → ℝ) (y : Plane) := √(induced Q g f y).det

def dual (A : Mat 2) (l : Plane →L[ℝ] ℝ) :=
  ⨆ v : {v : Plane // form A v v ≤ 1}, |l v.val|

variable {Q : Mat 3} {g : Field} {f : Plane → ℝ} {L : ℝ}
    (hQ : Qᵀ * Q = 1) (hg : ∀ x, (g x).PosDef) (hb : ∀ x, Comparable (g x))
    (hf : ContDiff ℝ ∞ f) (hl : ∀ y, ‖fderiv ℝ f y‖ ≤ L)

include hf in
theorem pullback (Q : Mat 3) (g : Field) (y u v : Plane) :
    form (induced Q g f y) u v = form (g (F Q f y))
      (fderiv ℝ (F Q f) y u) (fderiv ℝ (F Q f) y v) := by
  rw [induced,gamma_form,form_rotate,tangent hf,tangent hf]
  rfl

include hf in
theorem induced_regular (hs : ContDiff ℝ ∞ g) (Q : Mat 3) :
    ContDiffOn ℝ ∞ (field (induced Q g f)) univ := by
  have he (i j : Fin 2) : ContDiff ℝ ∞ (fun y => induced Q g f y i j) := by
    have hu := (smooth hf Q).fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
    have h := (contDiffOn_univ.mp (RicciCoordinates.field_regular hs.contDiffOn)).comp (smooth hf Q)
    simp_rw [← RicciCoordinates.form_axis,pullback hf]
    exact (h.clm_apply (hu.clm_apply contDiff_const)).clm_apply (hu.clm_apply contDiff_const)
  unfold field form
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (he i j).contDiffOn.smul contDiffOn_const

include hQ

include hg in
theorem induced_pos (f : Plane → ℝ) (y : Plane) : (induced Q g f y).PosDef :=
  gamma_positive (rotate_positive hQ hg _) _

include hg hf in
theorem induced_metric (hs : ContDiff ℝ ∞ g) : Chart.IsMetricOn (field (induced Q g f)) univ :=
  ⟨isOpen_univ,induced_regular hf hs Q,
    fun y _ => RicciCoordinates.form_symm
      (Matrix.isHermitian_iff_isSymm.mp (induced_pos hQ hg f y).isHermitian),
    fun y _ => RicciCoordinates.form_invertible (induced_pos hQ hg f y).det_pos.ne'⟩

include hb

theorem rotated_bounds (x : Ambient) : Comparable (rotate Q g x) := by
  intro v
  rw [form_rotate,← Local.norm_map hQ v]
  exact hb _ _

include hl in
theorem induced_bounds (y v : Plane) :
    1/2 * ‖v‖^2 ≤ form (induced Q g f y) v v ∧ form (induced Q g f y) v v ≤ M L * ‖v‖^2 :=
  bounds (rotated_bounds hQ hb _) ((norm_gradient f y).trans_le (hl y)) v

include hg hl in
theorem rho_bounds (y : Plane) :
    1/2 ≤ rho Q g f y ∧ rho Q g f y ≤ areaBound L ∧ areaBound L ≤ M L := by
  have h := density (Matrix.isHermitian_iff_isSymm.mp (rotate_positive hQ hg
      (Parabolic.Graph.point y (f y))).isHermitian) (rotated_bounds hQ hb _)
    ((norm_gradient f y).trans_le (hl y))
  exact ⟨h.1,h.2,areaBound_le L⟩

omit hQ in
include hf in
theorem scalar {h : Ambient → ℝ} (hh : ContDiff ℝ ∞ h) (y : Plane) :
    dual (induced Q g f y) (fderiv ℝ (h ∘ F Q f) y) ≤ √2 * ‖fderiv ℝ h (F Q f y)‖ := by
  letI : Nonempty {v : Plane // form (induced Q g f y) v v ≤ 1} := ⟨⟨0,by simp⟩⟩
  refine ciSup_le fun v => ?_
  have hd : ‖fderiv ℝ (F Q f) y v.val‖ ≤ √2 := by
    have hu := v.property
    rw [pullback hf] at hu
    exact Real.le_sqrt_of_sq_le (by linarith [(hb _ _).1.trans hu])
  rw [fderiv_comp y (hh.differentiable (by simp) _) ((smooth hf Q).differentiable (by simp) y),
    ContinuousLinearMap.comp_apply,← Real.norm_eq_abs,mul_comm]
  exact ((fderiv ℝ h _).le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

end Curvature.Initial.EntireGraph
