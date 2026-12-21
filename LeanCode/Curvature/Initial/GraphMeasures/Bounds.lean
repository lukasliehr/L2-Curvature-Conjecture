import Curvature.Initial.GraphMeasures.Density
import Curvature.Initial.EntireGraph

/-!
# Uniform operator bound and induced area of every leaf

Lemma 53.12 (`st:fd067-1:graph-measures`). The Euclidean domain
of the differential uses the square sum of the time and plane
lengths. The derivative formula holds on both closed faces.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.GraphMeasures
open Parabolic.Graph
open Continuity (times box region a rho dV area)
open RicciCoordinates (form)
open Sobolev (classicalGradient)

def DY (b : ℝ) (f : Label → ℝ) (w : Label) : WithLp 2 Label →L[ℝ] Ambient :=
  (fderivWithin ℝ (Φ f) (box b) w).comp
    ((WithLp.fstL 2 ℝ ℝ Plane).prod (WithLp.sndL 2 ℝ ℝ Plane))

namespace Data
variable {b : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)
include h

theorem gradient_eq {s : ℝ} (hs : s ∈ times b) (y : Plane) :
    classicalGradient (fun x => f (s,x)) y = slope f (s,y) :=
  PiLp.ext fun i => ((h.spatial hs).differentiable (by simp) y).lineDeriv_eq_fderiv.symm

theorem leaf_area {s : ℝ} (hs : s ∈ times b) :
    area g f s = EntireGraph.chartArea 1 g (fun y => f (s,y)) := by
  apply congrArg (Measure.withDensity volume)
  funext y
  simp only [EntireGraph.rho,EntireGraph.induced,Local.rotate,Matrix.transpose_one,
    Matrix.one_mul,Matrix.mul_one,euclideanOperator_one,h.gradient_eq hs]
  rfl

theorem W_bound (w : Label) (hw : w ∈ box b) : weight g f w ≤ 2 := by
  have hi := (positive_matrix_bounds (Matrix.isHermitian_iff_isSymm.mp
    (h.definite (Φ f w)).isHermitian) (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun v => by rw [← form_dot]; exact h.bounds _ _)).2.2 (q (slope f w))
  have hs : ‖q (slope f w)‖^2 ≤ 2 := by
    rw [q,point_norm_sq,norm_neg]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (h.tilt w hw) 2]
  apply Real.sqrt_le_iff.mpr
  rw [form_dot]
  exact ⟨by norm_num, hi.2.trans (by linarith)⟩

theorem dt_bound (w : Label) (hw : w ∈ box b) : dt w ≤ 5/2 := by
  have hs := (div_le_iff₀ (show 0 < weight g f w from W_pos (h.definite _) _)).mp
    (h.lapse w hw).2
  linarith [h.W_bound w hw]

theorem height_derivative (w : Label) (hw : w ∈ box b) (v : Label) :
    fderivWithin ℝ f (box b) w v = dt w * v.1 + ⟪slope f w,v.2⟫ := by
  have hd := (h.smooth.differentiableOn (by simp) w hw).hasFDerivWithinAt
  have hm : MapsTo (fun y => (w.1,y)) univ (box b) := fun _ _ => ⟨hw.1,trivial⟩
  have he := (hd.comp w.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) w.1 w.2).hasFDerivWithinAt hm)
    |>.hasFDerivAt univ_mem
  have hs : fderivWithin ℝ f (box b) w (0,v.2) = ⟪slope f w,v.2⟫ := by
    have hh := EntireGraph.differential (fun y => f (w.1,y)) w.2 v.2
    rw [h.gradient_eq hw.1] at hh
    exact (DFunLike.congr_fun he.fderiv.symm v.2).trans hh
  conv_lhs => arg 2; rw [show v = v.1 • ((1:ℝ),(0:Plane)) + (0,v.2) by ext <;> simp]
  rw [map_add,map_smul,smul_eq_mul,← h.speed_eq hw,hs,mul_comm]

theorem derivative_formula (w : Label) (hw : w ∈ box b) (v : WithLp 2 Label) :
    DY b f w v = point v.snd (dt w * v.fst + ⟪slope f w,v.snd⟫) := by
  have hd := (h.smooth.differentiableOn (by simp) w hw).hasFDerivWithinAt
  have he := pointMap.hasFDerivAt.comp_hasFDerivWithinAt w
    (hasFDerivAt_snd.hasFDerivWithinAt.prodMk hd)
  change fderivWithin ℝ (pointMap ∘ fun z => (z.2,f z)) (box b) w v.ofLp = _
  rw [he.fderivWithin (Continuity.box_unique h.span _ hw)]
  change point v.snd (fderivWithin ℝ f (box b) w v.ofLp) = _
  rw [h.height_derivative w hw]
  rfl

theorem op_bound (w : Label) (hw : w ∈ box b) : ‖DY b f w‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have h₁ : |dt w * v.fst| ≤ 5/2 * ‖v‖ := by
    rw [abs_mul,abs_of_pos (h.positive w hw),← Real.norm_eq_abs]
    exact mul_le_mul (h.dt_bound w hw) (WithLp.norm_fst_le ℝ v) (norm_nonneg _) (by norm_num)
  have h₂ : |⟪slope f w,v.snd⟫| ≤ 1 * ‖v‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul (h.tilt w hw) (WithLp.norm_snd_le ℝ v)
      (norm_nonneg _) zero_le_one)
  have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le ..).trans (add_le_add h₁ h₂)) 2
  rw [sq_abs] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [h.derivative_formula w hw,point_norm_sq]
  nlinarith only [hh,pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_snd_le ℝ v) 2,sq_nonneg ‖v‖]

end Data
end Curvature.Initial.GraphMeasures
