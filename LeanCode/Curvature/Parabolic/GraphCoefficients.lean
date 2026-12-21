import Curvature.Parabolic.GraphSetting
import Curvature.Parabolic.GraphCoefficients.Inverse

/-!
# Shifted coefficients for the graph equation

Lemma `st:parabolic:graph-coefficients`. Use the same threshold
at every level, time, horizontal point and height correction.
The matrix bound itself is independent of the exterior radius.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Real
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat form grad)

def leading (g : Field) (c t : ℝ) (y : Plane) (h : ℝ) (p : Plane) :=
  (gamma (g (point y (c+t+h))) p)⁻¹ - 1

def lower (g k : Field) (c t : ℝ) (y : Plane) (h : ℝ) (p : Plane) :=
  let x := point y (c+t+h)
  B (g x) (grad g x) (k x) p - 1

def epsilon (δ : ℝ) : ℝ := min (1/8) (δ / (8*√2))

theorem epsilon_pos {δ : ℝ} (h : 0 < δ) : 0 < epsilon δ :=
  lt_min (by norm_num) (by positivity)

theorem epsilon_le (δ : ℝ) : epsilon δ ≤ 1/8 := min_le_left _ _

theorem epsilon_small {δ : ℝ} (h : 0 < δ) : epsilon δ ≤ δ/8 := by
  refine (min_le_right _ _).trans (div_le_div_of_nonneg_left h.le (by norm_num) ?_)
  have hr : 1 ≤ √2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)
  linarith

variable {R e δ : ℝ} {g k : Field} {p : Plane}

theorem Data.leading_bounds (H : Data R g k) (hg : deviation g ≤ e) (he : e ≤ 1/8)
    (hp : ‖p‖ ≤ 2*e) (c t : ℝ) (y : Plane) (h : ℝ) :
    ‖euclideanOperator (leading g c t y h p)‖ ≤ 2*e ∧ ‖leading g c t y h p‖ ≤ 3*e :=
  (inverse_bounds (H.metric_symm _) ((H.deviation_le _).trans hg) he hp).2.2

theorem Data.leading_small (H : Data R g k) (hδ : 0 < δ) (hg : deviation g ≤ epsilon δ)
    (hp : ‖p‖ ≤ 2*epsilon δ) (c t : ℝ) (y : Plane) (h : ℝ) :
    ‖leading g c t y h p‖ ≤ 3*δ/4 :=
  (H.leading_bounds hg (epsilon_le δ) hp c t y h).2.trans (by linarith [epsilon_small hδ])

theorem shifted_coefficients (g k : Field) (c t : ℝ) (y : Plane) (h : ℝ) (p : Plane) :
    let x := point y (c+t+h)
    (leading g c t y h p,lower g k c t y h p) =
      ((gamma (g x) p)⁻¹ - 1,B (g x) (grad g x) (k x) p - 1) := rfl

end Curvature.Parabolic.Graph
