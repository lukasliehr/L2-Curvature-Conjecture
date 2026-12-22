import Curvature.Exterior.GraphBounds.Induced

/-!
# Ellipticity and inverse bounds for the graph

For `st:fd094-1:graph-domain`, a Frobenius defect of at most
one half gives a uniform inverse operator bound. Apply the latter
on only one side of the original defect.
-/

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GraphBounds

open Einstein (X Mat SpatialVector eta)
open Weighted.TensorChange (Comparable)
open Parabolic.Graph (form_dot form_inner form_one form_sub)

variable {A : Mat 3} {G : Mat 4} {p : SpatialVector}

theorem comparison (h : ‖A-1‖ ≤ 1/2) : Comparable A (1/2) 2 := by
  intro u
  have hh : |RicciCoordinates.form (A-1) u u| ≤ 1/2 * ‖u‖^2 := by
    rw [form_inner]
    have hm := (euclideanOperator (A-1)).le_of_opNorm_le
      ((opNorm_le_frobenius _).trans h) u
    exact (abs_real_inner_le_norm ..).trans ((mul_le_mul_of_nonneg_left hm
      (norm_nonneg _)).trans_eq (by ring))
  rw [form_sub,form_one,real_inner_self_eq_norm_sq,form_dot,abs_le] at hh
  constructor <;> linarith [sq_nonneg ‖u‖]

theorem invert (h : ‖A-1‖ ≤ 1/2) :
    IsUnit A ∧ ‖euclideanOperator A⁻¹‖ ≤ 2 ∧ ‖A⁻¹-1‖ ≤ 2*‖A-1‖ := by
  have ht := (opNorm_le_frobenius _).trans h
  obtain ⟨hu,hn⟩ := matrix_small_inverse (ht.trans_lt (by norm_num : (1:ℝ)/2 < 1))
  rw [show 1+(A-1)=A by abel] at hu hn
  have hi : ‖euclideanOperator A⁻¹‖ ≤ 2 :=
    hn.trans ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith))
  refine ⟨hu,hi,?_⟩
  have he : A⁻¹ - 1 = A⁻¹ * (1-A) := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]
  rw [he,norm_sub_rev A]
  exact (MatrixBounds.frobenius_mul _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))

/-- The compact set used later for higher graph derivatives stays
strictly inside the locus of invertible induced metrics. -/
theorem compact_range (hg : ‖G-eta.val‖ ≤ 1/8) (hp : ‖p‖ ≤ 1/4) :
    ‖induced G p - 1‖ < 1/2 ∧ IsUnit (induced G p) := by
  have hb : ‖induced G p - 1‖ < 1/2 := by
    refine (deviation G p).trans_lt ?_
    have h := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1+‖p‖^2)
    nlinarith [norm_nonneg p]
  exact ⟨hb,(invert hb.le).1⟩

end Curvature.Exterior.GraphBounds
