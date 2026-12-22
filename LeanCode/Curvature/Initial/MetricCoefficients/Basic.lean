import Curvature.Initial.PhysicalVelocity.Metric
import Curvature.Initial.Continuity.Data

/-!
# Ellipticity and the metric volume density

For `st:fm091-1:metric-coefficients`, the small quantity is the
sum of the essential bounds on entries of the *inverse* metric
perturbation. Continuity supplies the same bound at every point.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.MetricCoefficients
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open RicciCoordinates (Mat form)
open Sobolev (classicalGradient Gradient)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} (hg : Inversion.Metric g) (hη : η g ≤ 1/2)

abbrev One := Gradient 3 ℂ
abbrev Two := Gradient 3 One

def J (g : Field) (x : X) := √(g x).det

def lower (k : ℕ) := √((1/2:ℝ)^k * √((2/3:ℝ)^3))
def upper (k : ℕ) := √((3/2:ℝ)^k * √((2:ℝ)^3))

theorem lower_pos (k : ℕ) : 0 < lower k := by unfold lower; positivity
theorem upper_pos (k : ℕ) : 0 < upper k := by unfold upper; positivity

theorem lower_eq (k : ℕ) :
    lower k = (2:ℝ)^(-(k:ℝ)/2) * (2/3:ℝ)^((3:ℝ)/4) := by
  rw [lower,Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul (by positivity),one_div,
    Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity : (0:ℝ) ≤ 2)]
  congr 2 <;> push_cast <;> ring

theorem upper_eq (k : ℕ) : upper k = (3/2:ℝ)^((k:ℝ)/2) * (2:ℝ)^((3:ℝ)/4) := by
  rw [upper,Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul (by positivity)]
  congr 2 <;> push_cast <;> ring

include hg

theorem inverse_inverse : G (G g) = g := by
  funext x
  exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg.positive x).det_pos.ne')

theorem volume_equivalent : Continuity.dV g ≪ volume ∧ volume ≪ Continuity.dV g := by
  refine ⟨withDensity_absolutelyContinuous _ _,?_⟩
  have hh (x : X) : 0 < √(g x).det := Real.sqrt_pos.mpr (hg.positive x).det_pos
  have he : (Continuity.dV g).withDensity (fun x => (ENNReal.ofReal (√(g x).det))⁻¹) = volume :=
    withDensity_inv_same hg.smooth.continuous.matrix_det.sqrt.measurable.ennreal_ofReal
      (.of_forall fun x => (ENNReal.ofReal_pos.mpr (hh x)).ne')
      (.of_forall fun _ => ENNReal.ofReal_ne_top)
  exact he ▸ withDensity_absolutelyContinuous _ _

include hη

theorem inverse_near (x : X) : ‖G g x - 1‖ ≤ 1/2 := by
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [ofReal_norm,ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  exact (PhysicalVelocity.matrix_bound (Inversion.defect_smooth hg.inverse.smooth) x).trans hη

theorem inverse_bounds (x v : X) : 1/2 * ‖v‖^2 ≤ form (G g x) v v ∧
    form (G g x) v v ≤ 3/2 * ‖v‖^2 := by
  have he := (PhysicalVelocity.form_bound (G g x - 1) v).trans
    (mul_le_mul_of_nonneg_right (inverse_near hg hη x) (sq_nonneg _))
  rw [Parabolic.Graph.form_sub,Parabolic.Graph.form_one,real_inner_self_eq_norm_sq] at he
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]

theorem metric_bounds (x v : X) : 2/3 * ‖v‖^2 ≤ form (g x) v v ∧
    form (g x) v v ≤ 2 * ‖v‖^2 := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (hg.inverse.positive x).isHermitian
  have hh := (positive_matrix_bounds hs (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1/2:ℝ) ≤ 3/2) (fun u => by
      rw [← Parabolic.Graph.form_dot]
      exact inverse_bounds hg hη x u)).2.2 v
  rw [← Parabolic.Graph.form_dot,show (G g x)⁻¹ = g x from congrFun (inverse_inverse hg) x] at hh
  norm_num at hh
  exact hh

theorem determinant (x : X) : (2/3:ℝ)^3 ≤ (g x).det ∧ (g x).det ≤ 2^3 := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (hg.positive x).isHermitian
  exact (positive_matrix_bounds hs (by norm_num : (0:ℝ) < 2/3)
    (by norm_num : (2/3:ℝ) ≤ 2) (fun v => by
      rw [← Parabolic.Graph.form_dot]
      exact metric_bounds hg hη x v)).2.1

theorem density (x : X) : √((2/3:ℝ)^3) ≤ J g x ∧ J g x ≤ √((2:ℝ)^3) :=
  ⟨Real.sqrt_le_sqrt (determinant hg hη x).1,Real.sqrt_le_sqrt (determinant hg hη x).2⟩

theorem density_rpow (x : X) :
    (2/3:ℝ)^((3:ℝ)/2) ≤ J g x ∧ J g x ≤ (2:ℝ)^((3:ℝ)/2) := by
  have he := density hg hη x
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity),show ((3:ℕ):ℝ)*(1/2)=3/2 by norm_num] at he
  exact he

theorem op_inverse (x : X) : ‖euclideanOperator (G g x)‖ ≤ 3/2 :=
  (Parabolic.Graph.op_inverse (hg.positive x) (by norm_num : (0:ℝ) < 2/3)
    (fun v => (metric_bounds hg hη x v).1)).trans_eq (by norm_num)

theorem inverse_gradient (x : X) :
    ‖classicalGradient g x‖ ≤ 4 * ‖classicalGradient (G g) x‖ := by
  have hh : Annulus.Defects.comparison (G g) := by
    intro y v
    exact ⟨(inverse_bounds hg hη y v).1,(inverse_bounds hg hη y v).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩
  have he := PhysicalTransfer.inverse_gradient hg.inverse hh x
  rwa [inverse_inverse hg] at he

end Curvature.Initial.MetricCoefficients
