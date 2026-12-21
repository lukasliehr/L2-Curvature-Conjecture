import Curvature.Parabolic.Graph.CoefficientMap.Exterior
import Curvature.Calculus.MatrixBounds

/-!
# Sharp area distortion of the tilted plane

Lemma 49.38 (`st:fd062-3:graph`). Normalize the Euclidean Gram
matrix by its positive inverse square root before estimating the
metric determinant. This retains a single power of the area tilt.
-/

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Real
noncomputable section

namespace Curvature.Initial.EntireGraph
open Parabolic.Graph (Plane Ambient gamma gamma_form gamma_positive gamma_symm
  lift lift_norm_sq form_one form_dot form_inner)
open Parabolic.Graph.Coefficient (gamma_one square)
open RicciCoordinates (Mat form)

def M (L : ℝ) := 2 * (1 + L^2)
def areaBound (L : ℝ) := 2 * √(1 + L^2)

def Comparable (G : Mat 3) : Prop :=
  ∀ v, (1/2:ℝ) * ‖v‖^2 ≤ form G v v ∧ form G v v ≤ 2 * ‖v‖^2

theorem areaBound_pos (L : ℝ) : 0 < areaBound L := by unfold areaBound; positivity

theorem areaBound_le (L : ℝ) : areaBound L ≤ M L := by
  unfold areaBound M
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) (by norm_num)
  nlinarith [sq_nonneg L,sq_nonneg (L^2)]

theorem bounds {G : Mat 3} (h : Comparable G) {p : Plane} {L : ℝ} (hp : ‖p‖ ≤ L)
    (v : Plane) :
    (1/2:ℝ) * ‖v‖^2 ≤ form (gamma G p) v v ∧ form (gamma G p) v v ≤ M L * ‖v‖^2 := by
  rw [gamma_form]
  obtain ⟨hl,hu⟩ := h (lift p v)
  rw [lift_norm_sq] at hl hu
  refine ⟨by linarith [sq_nonneg ⟪p,v⟫],hu.trans ?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm p v).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg v))) 2
  rw [sq_abs,mul_pow] at hh
  unfold M
  linarith

theorem euclidean_det (p : Plane) : (gamma 1 p).det = 1 + ‖p‖^2 := by
  rw [gamma_one,Matrix.det_fin_two,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [square,vecMulVec_apply]
  ring

private theorem congruence (S A : Mat 2) (v : Plane) :
    form (Sᵀ * A * S) v v = form A (euclideanOperator S v) (euclideanOperator S v) := by
  rw [form_dot,form_dot,Matrix.mul_assoc,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]
  rfl

private theorem det_pair {A B : Mat 2} (ha : A.IsSymm) (hb : B.PosDef)
    (h : ∀ v : Plane, (1/2:ℝ) * form B v v ≤ form A v v ∧
      form A v v ≤ 2 * form B v v) :
    (1/2:ℝ)^2 * B.det ≤ A.det ∧ A.det ≤ 2^2 * B.det := by
  obtain ⟨S,⟨hs,hss⟩,_⟩ := MatrixBounds.square_root hb.inv
  have ht := (Matrix.isHermitian_iff_isSymm.mp hs.isHermitian).eq
  have hid : Sᵀ * B * S = 1 := by
    have hu := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb.det_pos.ne')
    rw [← hss,pow_two,Matrix.mul_assoc] at hu
    rw [ht]
    exact mul_eq_one_comm.mp hu
  have he (v : Plane) : form B (euclideanOperator S v) (euclideanOperator S v) = ‖v‖^2 := by
    rw [← congruence,hid,form_one,real_inner_self_eq_norm_sq]
  have hm : (Sᵀ * A * S).IsSymm := by
    rw [Matrix.IsSymm,transpose_mul,transpose_mul,transpose_transpose,ha.eq,Matrix.mul_assoc]
  have hd := (positive_matrix_bounds hm (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun v => by rw [← form_dot,congruence,← he]; exact h _)).2.1
  have hk : (Sᵀ * A * S).det * B.det = A.det := by
    have ih := congrArg Matrix.det hid
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at ih
    rw [Matrix.det_mul,Matrix.det_mul]
    linear_combination A.det * ih
  exact ⟨(mul_le_mul_of_nonneg_right hd.1 hb.det_pos.le).trans_eq hk,
    hk.symm.trans_le (mul_le_mul_of_nonneg_right hd.2 hb.det_pos.le)⟩

theorem density {G : Mat 3} (hs : G.IsSymm) (h : Comparable G)
    {p : Plane} {L : ℝ} (hp : ‖p‖ ≤ L) :
    1/2 ≤ √(gamma G p).det ∧ √(gamma G p).det ≤ areaBound L := by
  have hd := det_pair (gamma_symm hs p) (gamma_positive Matrix.PosDef.one p)
    (fun v => by simp only [gamma_form,form_one,real_inner_self_eq_norm_sq]; exact h _)
  rw [euclidean_det] at hd
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖p‖]),
    Real.sqrt_le_iff.mpr ⟨(areaBound_pos L).le,?_⟩⟩
  rw [areaBound,mul_pow,Real.sq_sqrt (by positivity)]
  exact hd.2.trans (by gcongr)

end Curvature.Initial.EntireGraph
