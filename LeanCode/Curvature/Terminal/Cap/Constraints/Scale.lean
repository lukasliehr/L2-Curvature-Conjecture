import Curvature.Extension.Classical.Data

/-!
# Constant scaling of the Cartesian constraints

Lemma 125.6 (`st:fd188-1:cap-data`). The labels stay fixed. A
constant factor on the metric cancels in the connection. For the
weights r⁻² and r⁻¹ the trace and divergence acquire one power of r
and the two sides of the scalar equation acquire two.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.Cap

open Extension.Classical (X Matrix3 Spatial metricTrace divergence normKsq scalarCurvature christoffel)
open Extension.Radial (partial₁)

variable {r : ℝ} (hr : 0 < r) (g k : X → Matrix3)

/-- The formula also holds outside a chart, where a total matrix
representative may be singular. -/
private theorem inverse_scale {a : ℝ} (ha : 0 < a) (A : Matrix3) :
    (a • A)⁻¹ = a⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · letI := invertibleOfNonzero ha.ne'
    rw [Matrix.inv_smul _ _ h,invOf_eq_inv]
  · have hh : ¬ IsUnit (a • A).det := by
      rw [Matrix.det_smul]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hh,Matrix.nonsing_inv_apply_not_isUnit _ h,
      smul_zero]

private theorem partial_scale (a : ℝ) (i j l : Spatial) (x : X) :
    partial₁ i (fun y => (a • k) y j l) x = a * partial₁ i (fun y => k y j l) x := by
  change fderiv ℝ (a • (fun y => k y j l)) x (Extension.Radial.basisVector i) = _
  rw [fderiv_const_smul_field]
  rfl

theorem connection_scale {a : ℝ} (ha : 0 < a) (l i j : Spatial) :
    christoffel partial₁ (a • g) l i j = christoffel partial₁ g l i j := by
  funext x
  simp only [christoffel,partial_scale]
  simp only [Pi.smul_apply,inverse_scale ha,
    Matrix.smul_apply,smul_eq_mul,← mul_add,← mul_sub]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp

include hr

theorem trace_scale (x : X) :
    metricTrace ((r^2)⁻¹ • g) (r⁻¹ • k) x = r * metricTrace g k x := by
  simp only [metricTrace,Pi.smul_apply,inverse_scale (show 0 < (r^2)⁻¹ by positivity),
    inv_inv,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  field_simp

theorem norm_scale (x : X) :
    normKsq ((r^2)⁻¹ • g) (r⁻¹ • k) x = r^2 * normKsq g k x := by
  simp only [normKsq,Pi.smul_apply,inverse_scale (show 0 < (r^2)⁻¹ by positivity),
    inv_inv,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  field_simp

theorem scalar_scale (x : X) :
    scalarCurvature partial₁ ((r^2)⁻¹ • g) x = r^2 * scalarCurvature partial₁ g x := by
  have ha : 0 < (r^2)⁻¹ := by positivity
  simp only [scalarCurvature,connection_scale g ha,Pi.smul_apply,inverse_scale ha,inv_inv,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem divergence_scale (x : X) :
    divergence partial₁ ((r^2)⁻¹ • g) (r⁻¹ • k) x = r • divergence partial₁ g k x := by
  have ha : 0 < (r^2)⁻¹ := by positivity
  ext j
  simp only [divergence,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul,connection_scale g ha,
    partial_scale]
  simp only [Pi.smul_apply,inverse_scale ha,inv_inv,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have he (A B C D : ℝ) : A * (r⁻¹ * B) + C * (r⁻¹ * D) = r⁻¹ * (A * B + C * D) := by ring
  simp only [he,← Finset.mul_sum,← mul_sub]
  field_simp

end Curvature.Terminal.Cap
