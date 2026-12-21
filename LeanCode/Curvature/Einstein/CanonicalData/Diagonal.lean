import Curvature.Einstein.Signature.Blocks
import Curvature.Einstein.CanonicalRegions
import Curvature.Einstein.Coordinates
import Curvature.Analysis.PositiveMatrix

/-!
# Canonical diagonal values

For `st:einstein-a:canonical`(1) and `st:einstein-b:setting`, the
time-space decomposition is orthogonal in the Euclidean operator norm.
Both the spatial block and its inverse have the bounds in the same
positive interval.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.CanonicalData

def diag (a : Sym 3) : Sym 4 :=
  symmetric (block (-1) 0 0 a.val) (by rw [Matrix.IsSymm,block_transpose,(symm a).eq])

@[simp] theorem diag_val (a : Sym 3) : (diag a).val = block (-1) 0 0 a.val := rfl

variable {a : Sym 3} {Λ : ℝ}

theorem diag_mul_inv (ha : a.val.PosDef) :
    (diag a).val * block (-1) 0 0 a.val⁻¹ = 1 := by
  rw [diag_val,block_mul,a.val.mul_nonsing_inv (a.val.isUnit_iff_isUnit_det.mp ha.isUnit)]
  simp

theorem diag_inv (ha : a.val.PosDef) : (diag a).val⁻¹ = block (-1) 0 0 a.val⁻¹ :=
  inv_eq_right_inv (diag_mul_inv ha)

theorem diag_unit (ha : a.val.PosDef) : IsUnit (diag a).val :=
  IsUnit.of_mul_eq_one _ (diag_mul_inv ha)

theorem diag_admissible (ha : a.val.PosDef) : diag a ∈ admissible := by
  refine ⟨diag_unit ha,?_⟩
  rw [diag_inv ha]
  exact ⟨neg_one_lt_zero,ha.inv⟩

private theorem norm_prepend (r : ℝ) (x : Vec 3) :
    ‖WithLp.toLp 2 (prepend r x)‖ ^ 2 = r^2 + ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  rfl

private theorem block_action (A : Mat 3) (r : ℝ) (v : SpatialVector) :
    ‖(toLpLin 2 2 (block (-1) 0 0 A)) (WithLp.toLp 2 (prepend r v.ofLp))‖^2 =
      r^2 + ‖(toLpLin 2 2 A) v‖^2 := by
  rw [toLpLin_apply,toLpLin_apply,WithLp.ofLp_toLp,block_mulVec,norm_prepend]
  simp

theorem diagonal_norm (A : Mat 3) : ‖block (-1) 0 0 A‖ = max 1 ‖A‖ := by
  let c := max 1 ‖A‖
  have hc : 1 ≤ c := le_max_left _ _
  have hp := zero_le_one.trans hc
  apply le_antisymm
  · rw [l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ hp
    intro w
    let r := w 0
    let v : SpatialVector := WithLp.toLp 2 (Fin.tail w.ofLp)
    have he : w = WithLp.toLp 2 (prepend r v.ofLp) := by
      exact congrArg (WithLp.toLp 2) (prepend_eta w.ofLp).symm
    rw [he]
    change ‖(toLpLin 2 2 (block (-1) 0 0 A)) _‖ ≤ _
    apply le_of_sq_le_sq _ (mul_nonneg hp (norm_nonneg _))
    rw [block_action,mul_pow,norm_prepend,mul_add]
    refine add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hc)) ?_
    have hb : ‖(toLpLin 2 2 A) v‖ ≤ c * ‖v‖ :=
      (A.l2_opNorm_mulVec v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  refine max_le ?_ ?_
  · simpa using matrix_entry_le (block (-1) 0 0 A) 0 0
  rw [l2_opNorm_def A]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have he := (block (-1) 0 0 A).l2_opNorm_mulVec (WithLp.toLp 2 (prepend 0 v.ofLp))
  have hs : ‖(toLpLin 2 2 (block (-1) 0 0 A)) (WithLp.toLp 2 (prepend 0 v.ofLp))‖^2 ≤
      (‖block (-1) 0 0 A‖ * ‖WithLp.toLp 2 (prepend 0 v.ofLp)‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [block_action,mul_pow,norm_prepend,zero_pow (by decide : 2 ≠ 0),zero_add,zero_add,
    WithLp.toLp_ofLp,← mul_pow] at hs
  exact le_of_sq_le_sq hs (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem norm_bound {A : Mat 3} (ha : A.PosDef) (hΛ : 0 ≤ Λ)
    (hu : ∀ v : SpatialVector, v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ Λ * ‖v‖^2) : ‖A‖ ≤ Λ := by
  let H := ha.isHermitian
  have he : ‖A‖ = ‖H.eigenvalues‖ := by
    conv_lhs => rw [H.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
    rfl
  rw [he]
  refine (pi_norm_le_iff_of_nonneg hΛ).mpr fun i => ?_
  have hi := hu (H.eigenvectorBasis i)
  rw [H.mulVec_eigenvectorBasis,dotProduct_smul,← Symmetric.inner_eq_dot,
    real_inner_self_eq_norm_sq,H.eigenvectorBasis.norm_eq_one,one_pow,mul_one,smul_eq_mul,mul_one] at hi
  rw [Real.norm_of_nonneg (ha.eigenvalues_pos i).le]
  exact hi

theorem diag_mem (hΛ : 1 ≤ Λ)
    (ha : ∀ v : SpatialVector, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ a.val *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ a.val *ᵥ v.ofLp ≤ Λ * ‖v‖^2) : diag a ∈ canonicalSet Λ := by
  have hΛ' := zero_lt_one.trans_le hΛ
  have hl := inv_le_one_of_one_le₀ hΛ
  have hi := (positive_matrix_bounds (symm a) (inv_pos.mpr hΛ') (hl.trans hΛ) ha).2.2
  have hp : a.val.PosDef := by
    apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (symm a))
    intro v hv
    let w : SpatialVector := WithLp.toLp 2 v
    have hw : w ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    rw [star_trivial]
    exact (mul_pos (inv_pos.mpr hΛ') (sq_pos_of_pos (norm_pos_iff.mpr hw))).trans_le (ha w).1
  refine ⟨diag_unit hp,?_⟩
  rw [diag_inv hp,diag_val,diagonal_norm,diagonal_norm]
  exact ⟨max_le hΛ (norm_bound hp hΛ'.le fun v => (ha v).2),
    max_le hΛ (norm_bound hp.inv hΛ'.le fun v => by simpa only [inv_inv] using (hi v).2),
    neg_le_neg hl,fun v => (hi v).1⟩

end Curvature.Einstein.CanonicalData
