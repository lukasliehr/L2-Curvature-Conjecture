import Curvature.Parabolic.GraphCoefficients.Bilinear

/-!
# Sharp inverse graph estimates

The lower bound is tested on inverse images, before using
the perturbation estimate. The two-column Hilbert sum gives
the Frobenius estimate.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Real
noncomputable section

namespace Curvature.Parabolic.Graph

open RicciCoordinates (Mat form)
open Sobolev (Domain)

variable {n : ℕ} {A : Mat n} {a e : ℝ} {G : Mat 3} {p : Plane}

theorem op_inverse (h : A.PosDef) (ha : 0 < a) (hl : ∀ v, a*‖v‖^2 ≤ form A v v) :
    ‖euclideanOperator A⁻¹‖ ≤ a⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le)
  intro x
  let v := euclideanOperator A⁻¹ x
  have he : euclideanOperator A v = x := by
    rw [show v = euclideanOperator A⁻¹ x by rfl,← euclideanOperator_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),euclideanOperator_one]
  rw [le_inv_mul_iff₀ ha]
  change a * ‖v‖ ≤ ‖x‖
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · rw [← hv,mul_zero]
    exact norm_nonneg _
  have hb := hl v
  rw [form_inner,he,sq] at hb
  have hh := hb.trans (real_inner_le_norm v x)
  rw [mul_left_comm a] at hh
  exact le_of_mul_le_mul_left hh hv

theorem op_mul (A B : Mat n) :
    ‖euclideanOperator (A*B)‖ ≤ ‖euclideanOperator A‖ * ‖euclideanOperator B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [euclideanOperator_mul,mul_assoc]
  exact ((euclideanOperator A).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((euclideanOperator B).le_opNorm _) (norm_nonneg _))

theorem op_difference (h : A.PosDef) :
    ‖euclideanOperator (A⁻¹-1)‖ ≤ ‖euclideanOperator A⁻¹‖ * ‖euclideanOperator (A-1)‖ := by
  have he : A⁻¹ * (A-1) = -(A⁻¹-1) := by
    rw [mul_sub,mul_one,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),neg_sub]
  have hn : euclideanOperator (-(A⁻¹-1)) = -euclideanOperator (A⁻¹-1) := by
    ext x i
    rw [_root_.neg_apply,euclideanOperator_apply,euclideanOperator_apply,
      Matrix.neg_mulVec]
    rfl
  have hh := op_mul A⁻¹ (A-1)
  rwa [he,hn,norm_neg] at hh

theorem frobenius_two {A : Mat 2} (he : 0 ≤ e) (h : ‖euclideanOperator A‖ ≤ 2*e) :
    ‖A‖ ≤ 3*e := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  apply le_of_sq_le_sq _ (by positivity)
  rw [matrix_basis_sum A b]
  have hh (i : Fin 2) : ‖euclideanOperator A (b i)‖ ≤ 2*e :=
    ((euclideanOperator A).le_opNorm _).trans (by rw [b.orthonormal.1 i,mul_one]; exact h)
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hh i) 2)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith [sq_nonneg e]

theorem inverse_arithmetic (h : 0 ≤ e) (he : e ≤ 1/8) :
    (1-e)⁻¹ * (e * (4*e+1+4*e^2)) ≤ 2*e := by
  rw [inv_mul_le_iff₀ (by linarith : 0 < 1-e)]
  rw [show (1-e)*(2*e) = e*(2*(1-e)) by ring]
  exact mul_le_mul_of_nonneg_left
    (by nlinarith [mul_le_mul_of_nonneg_left he h]) h

theorem inverse_bounds (hs : G.IsSymm) (hg : ‖euclideanOperator (G-1)‖ ≤ e)
    (he : e ≤ 1/8) (hp : ‖p‖ ≤ 2*e) :
    (∀ v, (1-e) * ‖v‖^2 ≤ form (gamma G p) v v) ∧
    ‖euclideanOperator (gamma G p)⁻¹‖ ≤ (1-e)⁻¹ ∧
    ‖euclideanOperator ((gamma G p)⁻¹-1)‖ ≤ 2*e ∧ ‖(gamma G p)⁻¹-1‖ ≤ 3*e := by
  have hl : 0 < 1-e := by linarith
  have h₀ := (norm_nonneg _).trans hg
  have ha := gamma_lower hg (by linarith) p
  have hG : G.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr hs,?_⟩
    intro v hv
    let x : Ambient := WithLp.toLp 2 v
    have hx : x ≠ 0 := fun h => hv (congrArg (fun y : Ambient => y.ofLp) h)
    have hh := (mul_pos hl (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (ambient_lower hg x)
    rw [form_dot] at hh
    rw [star_trivial]
    exact hh
  have hγ := gamma_positive hG p
  have hi := op_inverse hγ hl ha
  have hd := (op_difference hγ).trans ((mul_le_mul hi (gamma_error hg hp) (norm_nonneg _)
      (inv_nonneg.mpr hl.le)).trans (inverse_arithmetic h₀ he))
  exact ⟨ha,hi,hd,frobenius_two h₀ hd⟩

end Curvature.Parabolic.Graph
