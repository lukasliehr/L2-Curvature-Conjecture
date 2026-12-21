import Curvature.Geometry.HarmonicBackground.Calculus
import Curvature.LinearAlgebra.Determinant
import Mathlib.Analysis.Matrix.Order

/-!
# Elliptic square roots and coefficient derivatives

Part 3, `st:fm014-1:matrices`. Use the positive square root in the
matrix order. The Euclidean operator norm controls multiplication on
either side of a matrix in the Frobenius norm.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Real Topology
noncomputable section

namespace Curvature.MatrixBounds

variable {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}

open scoped MatrixOrder in
theorem square_root (ha : A.PosDef) :
    ∃! Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef ∧ Q ^ 2 = A := by
  have he := CFC.sq_sqrt A ha.posSemidef.nonneg
  have hi : IsUnit (CFC.sqrt A) := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro h
    have H := ha.det_pos
    rw [← he,Matrix.det_pow,h] at H
    norm_num at H
  refine ⟨CFC.sqrt A,⟨(CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr hi,he⟩,?_⟩
  rintro Q ⟨hp,hq⟩
  exact (CFC.sqrt_sq Q hp.posSemidef.nonneg).symm.trans (congrArg CFC.sqrt hq)

theorem frobenius_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * B‖ ≤ ‖euclideanOperator A‖ * ‖B‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  apply le_of_sq_le_sq _ (by positivity)
  rw [matrix_basis_sum _ e,mul_pow,matrix_basis_sum _ e,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [euclideanOperator_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((euclideanOperator A).le_opNorm _) _

theorem frobenius_le (Q : Matrix (Fin n) (Fin n) ℝ) :
    ‖Q‖ ≤ √(n : ℝ) * ‖euclideanOperator Q‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  apply le_of_sq_le_sq _ (by positivity)
  rw [matrix_basis_sum _ e,mul_pow,Real.sq_sqrt (by positivity)]
  have he (i) : ‖euclideanOperator Q (e i)‖ ≤ ‖euclideanOperator Q‖ := by
    simpa using (euclideanOperator Q).le_opNorm (e i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (he i) 2

private theorem root_norm (hs : Q.IsSymm) (he : Q ^ 2 = A) (hb : 0 ≤ b)
    (hu : ∀ v : EuclideanSpace ℝ (Fin n), v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ b * ‖v‖ ^ 2) :
    ‖euclideanOperator Q‖ ≤ √b := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [← gram_matrix_form,hs.eq,← sq,he,mul_pow,Real.sq_sqrt hb]
  exact hu v

theorem elliptic (hs : A.IsSymm) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ v : EuclideanSpace ℝ (Fin n), a * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ b * ‖v‖ ^ 2) :
    ‖A‖ ≤ √(n : ℝ) * b ∧ ∃ Q : Matrix (Fin n) (Fin n) ℝ, Q.PosDef ∧ Q ^ 2 = A ∧
      (∀ R : Matrix (Fin n) (Fin n) ℝ, R.PosDef → R ^ 2 = A → R = Q) ∧
      Q⁻¹ * A * Q⁻¹ = 1 ∧ ‖euclideanOperator Q‖ ≤ √b ∧
      ‖euclideanOperator Q⁻¹‖ ≤ a ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : Matrix (Fin n) (Fin n) ℝ, ‖Q⁻¹ * M * Q⁻¹‖ ≤ a⁻¹ * ‖M‖ := by
  have hp : A.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs)
    intro x hx
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h => hx (congrArg WithLp.ofLp h)
    rw [star_trivial]
    exact (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (h v).1
  obtain ⟨Q,⟨hq,he⟩,huniq⟩ := square_root hp
  have hsym := Matrix.isHermitian_iff_isSymm.mp hq.isHermitian
  have hu := root_norm hsym he (ha.le.trans hab) fun v => (h v).2
  have hi := root_norm hsym.inv (show Q⁻¹ ^ 2 = A⁻¹ by rw [Matrix.inv_pow',he])
    (inv_nonneg.mpr ha.le) fun v => ((positive_matrix_bounds hs ha hab h).2.2 v).2
  refine ⟨?_,Q,hq,he,fun R hR hR' => huniq R ⟨hR,hR'⟩,?_,hu,?_,?_⟩
  · rw [← he,sq]
    apply (frobenius_mul Q Q).trans
    calc
      _ ≤ √b * (√(n : ℝ) * √b) :=
        mul_le_mul hu ((frobenius_le Q).trans (mul_le_mul_of_nonneg_left hu (by positivity)))
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_left_comm,← sq,Real.sq_sqrt (ha.le.trans hab)]
  · have hh := isUnit_iff_ne_zero.mpr hq.det_pos.ne'
    rw [← he,sq,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hh,Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hh]
  · rwa [Real.rpow_neg ha.le,← Real.sqrt_eq_rpow,← Real.sqrt_inv]
  · intro M
    have ht : ‖M * Q⁻¹‖ ≤ ‖euclideanOperator Q⁻¹‖ * ‖M‖ := by
      rw [← frobenius_transpose (M * Q⁻¹),transpose_mul,hsym.inv.eq,← frobenius_transpose M]
      exact frobenius_mul _ _
    rw [Matrix.mul_assoc]
    refine (frobenius_mul _ _).trans ?_
    have hl := mul_le_mul_of_nonneg_left ht (norm_nonneg (euclideanOperator Q⁻¹))
    rw [← mul_assoc,← sq] at hl
    have hh := pow_le_pow_left₀ (norm_nonneg _) hi 2
    rw [Real.sq_sqrt (inv_nonneg.mpr ha.le)] at hh
    exact hl.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

section Calculus

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Matrix ι ι ℝ} {x : E}

theorem smooth_inverse {U : Set E} (hf : ContDiffOn ℝ ∞ F U) (hu : ∀ y ∈ U, (F y).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => (F y)⁻¹) U := fun y hy =>
  (HarmonicBackground.inverse_frobenius (hu y hy)).1.comp_contDiffWithinAt y (hf y hy)

theorem inverse_derivative (hf : DifferentiableAt ℝ F x) (hu : (F x).det ≠ 0) (v : E) :
    fderiv ℝ (fun y => (F y)⁻¹) x v =
      -(F x)⁻¹ * fderiv ℝ F x v * (F x)⁻¹ := by
  obtain ⟨hd,he⟩ := HarmonicBackground.inverse_frobenius hu
  exact (DFunLike.congr_fun (fderiv_comp x (hd.differentiableAt (by simp)) hf) v).trans (he _)

theorem det_derivative (hf : DifferentiableAt ℝ F x) (hu : (F x).det ≠ 0) (v : E) :
    fderiv ℝ (fun y => (F y).det) x v =
      (F x).det * ((F x)⁻¹ * fderiv ℝ F x v).trace := by
  have he (i j : ι) : DifferentiableAt ℝ (fun y => F y i j) x := by
    let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ := {
      toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact L.toContinuousLinearMap.differentiableAt.comp x hf
  have hd : DifferentiableAt ℝ (fun y => (F y).det) x := by
    simp_rw [Matrix.det_apply']
    apply DifferentiableAt.fun_sum
    intro σ _
    apply DifferentiableAt.const_mul
    fun_prop
  have hL : HasDerivAt (fun s : ℝ => F (x + s • v)) (fderiv ℝ F x v) 0 :=
    hf.hasFDerivAt.hasLineDerivAt v
  have hD := hasDerivAt_det hL (by simp [hu])
  simp only [zero_smul,add_zero] at hD
  exact (hd.hasFDerivAt.hasLineDerivAt v).unique hD

end Calculus
end Curvature.MatrixBounds
