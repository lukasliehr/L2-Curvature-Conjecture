import Curvature.Initial.IncomingCoefficients.Basic

/-!
# Pointwise comparison for the metric and drift

Lemma `st:fd067-2:incoming`. The bound on the derivative of the
inverse matrix uses the actual spatial derivative on each leaf,
including the two ends of the graph interval.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.IncomingCoefficients
open Parabolic.Graph (Field Ambient Plane Label Φ metric normal horizontal)
open RicciCoordinates (Mat form grad)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box a bulk leafSup gradLength thetaLength tangentLength)
open SpatialBounds (induced thetaSize Bγ gammaChange gammaConnection planeSup)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Parabolic.Graph (gamma_positive slope vertical point_split point_norm_sq)
open ConnectionTrace (inv_bound matrix_sq matrix_entry)
variable {C ε b c d : ℝ} {g k : Field} {f dt : Label → ℝ}
    {Q : Mat 3} {S : WithTop ℝ} {u : Continuity.Incoming (rotate Q g) (rotate Q k) S}

theorem horizontal_le (v : Ambient) : ‖horizontal v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := point_norm_sq (horizontal v) (vertical v)
  rw [point_split] at he
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem horizontal_zero : horizontal (axis 2) = 0 := by
  simpa only [one_smul,Parabolic.Graph.horizontal_point] using
    congrArg horizontal (ConnectionTrace.point_vertical_smul 1).symm

variable (h : GraphMeasures.Data b g f dt) {w : Label} (hw : w ∈ box b)
include h

theorem leaf_metric (s : ℝ) (hs : s ∈ times b) :
    RicciCoordinates.Metric₂ (induced g f s) univ := by
  have sm : ContDiff ℝ ∞ (induced g f s) :=
    ConnectionTrace.smooth (w := (s,0)) h.metric (h.spatial hs)
  have hh (y : Plane) : (induced g f s y).PosDef := gamma_positive (h.definite _) _
  exact ⟨isOpen_univ,(sm.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
    fun y _ => Matrix.isHermitian_iff_isSymm.mp (hh y).isHermitian,
    fun y _ => (hh y).det_pos.ne'⟩

include hw

theorem inverse_norm : ‖(metric g f w)⁻¹‖ ≤ 4 := by
  have hp : (metric g f w).PosDef := gamma_positive (h.definite _) _
  have hb := inv_bound hp (fun v => (h.metric_bounds w hw v).1)
  apply le_of_sq_le_sq _ (by norm_num)
  exact (matrix_sq (fun i j => (matrix_entry _ i j).trans hb)).trans (by norm_num)

theorem A_norm : ‖A g f w‖ ≤ 4 * ‖metric g f w - 1‖ := by
  let G := metric g f w
  have hp : G.PosDef := gamma_positive (h.definite _) _
  have he : A g f w = -(G⁻¹ * (G - 1)) := by
    rw [Matrix.mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
      Matrix.mul_one,neg_sub]
    rfl
  rw [he,norm_neg]
  exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (inverse_norm h hw) (norm_nonneg _))

theorem B_norm : ‖B g f dt w‖ ≤
    2 * ‖Parabolic.Graph.normal g f w - axis 2‖ := by
  have ha := h.lapse w hw
  rw [B,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ a g f dt w)]
  have he := horizontal_le (Parabolic.Graph.normal g f w - axis 2)
  rw [map_sub,horizontal_zero,sub_zero] at he
  exact mul_le_mul (by linarith) he (norm_nonneg _) (by norm_num)

theorem derivative (i : Fin 2) :
    grad (fun y => A g f (w.1,y)) w.2 i = -((metric g f w)⁻¹ *
      grad (induced g f w.1) w.2 i * (metric g f w)⁻¹) := by
  have he := (leaf_metric h w.1 hw.1).inverse_part (mem_univ w.2) i
  change fderiv ℝ (fun y => (induced g f w.1 y)⁻¹ - 1) w.2 (RicciCoordinates.axis i) = _
  rw [fderiv_sub_const]
  exact he

theorem derivative_le (i : Fin 2) :
    ‖grad (fun y => A g f (w.1,y)) w.2 i‖ ≤ 16 * ‖grad (induced g f w.1) w.2 i‖ := by
  rw [derivative h hw,norm_neg]
  have hi := inverse_norm h hw
  exact (norm_mul_le ..).trans ((mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) hi (norm_nonneg _) (by positivity)).trans_eq
      (by ring))

theorem change_le : change g f w ≤ 16 * gammaChange g f w := by
  rw [change,gammaChange]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (derivative_le h hw i) 2).trans_eq (mul_pow ..)

end Curvature.Initial.IncomingCoefficients
