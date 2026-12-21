import Curvature.Einstein.Signature.Schur

/-!
# Inertia and signs of the original coefficient matrix

Part (1) of `st:einstein-a:regions`. The two coordinate subspaces
of the block diagonal form give lower bounds for the positive and
negative indices. Counting the signs in the full indexed spectrum
makes both inequalities sharp, including multiplicities.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein
open Symmetric (positiveIndex negativeIndex)

private def spaceIn : Vec 3 →ₗ[ℝ] Vec 4 where
  toFun := prepend 0
  map_add' x y := by funext i; cases i using Fin.cases <;> simp
  map_smul' a x := by funext i; cases i using Fin.cases <;> simp

private def timeIn : ℝ →ₗ[ℝ] Vec 4 where
  toFun s := prepend s 0
  map_add' s t := by funext i; cases i using Fin.cases <;> simp
  map_smul' a s := by funext i; cases i using Fin.cases <;> simp

private theorem indices_le {z : Mat 4} (hz : z.IsSymm) :
    positiveIndex z + negativeIndex z ≤ 4 := by
  let e := (Matrix.isHermitian_iff_isSymm.mpr hz).eigenvalues
  have hd : Disjoint {i | 0 < e i} {i | e i < 0} :=
    disjoint_left.mpr fun i h h' => lt_asymm (show 0 < e i from h) (show e i < 0 from h')
  obtain ⟨hp,hn⟩ := Symmetric.eigenvalue_counts hz
  rw [hp,hn,← Set.ncard_union_eq hd]
  exact (Set.ncard_le_card _).trans_eq (by simp)

theorem diagonal_indices {s : ℝ} {W : Mat 3} (hs : s < 0) (hW : W.PosDef) :
    positiveIndex (block s 0 0 W) = 3 ∧ negativeIndex (block s 0 0 W) = 1 := by
  let D := block s 0 0 W
  have hd : D.IsSymm := by
    rw [Matrix.IsSymm,show D = block s 0 0 W from rfl,block_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian).eq]
  have hp : 3 ≤ positiveIndex D := by
    have hi : Function.Injective spaceIn :=
      fun x y h => funext fun i => congrFun h i.succ
    refine (Symmetric.maximal_dimensions D).1.2 ⟨spaceIn.range,?_,?_⟩
    · rw [LinearMap.finrank_range_of_inj hi]
      simp [Vec]
    · intro u hu
      obtain ⟨x,hx⟩ := u.property
      have h₀ : x ≠ 0 := by
        intro h
        apply hu
        exact Subtype.ext (hx.symm.trans ((congrArg spaceIn h).trans (map_zero _)))
      rw [QuadraticMap.restrict_apply,← hx,Symmetric.quadratic_apply]
      change 0 < prepend 0 x ⬝ᵥ block s 0 0 W *ᵥ prepend 0 x
      rw [block_mulVec,prepend_dot,zero_mul,zero_add,zero_smul,zero_add]
      simpa only [star_trivial] using hW.dotProduct_mulVec_pos h₀
  have hn : 1 ≤ negativeIndex D := by
    have hi : Function.Injective timeIn := fun _ _ h => congrFun h 0
    refine (Symmetric.maximal_dimensions D).2.2 ⟨timeIn.range,?_,?_⟩
    · rw [LinearMap.finrank_range_of_inj hi,finrank_self]
    · intro u hu
      obtain ⟨a,ha⟩ := u.property
      have h₀ : a ≠ 0 := by
        intro h
        apply hu
        exact Subtype.ext (ha.symm.trans ((congrArg timeIn h).trans (map_zero _)))
      rw [QuadraticMap.restrict_apply,← ha]
      change 0 < -D.toQuadraticForm' (timeIn a)
      rw [Symmetric.quadratic_apply]
      change 0 < -(prepend a 0 ⬝ᵥ block s 0 0 W *ᵥ prepend a 0)
      rw [block_mulVec,prepend_dot,zero_dotProduct,zero_dotProduct,add_zero,add_zero]
      exact (mul_pos (neg_pos.mpr hs) (sq_pos_of_ne_zero h₀)).trans_eq (by ring)
  have he := indices_le hd
  change positiveIndex D = 3 ∧ negativeIndex D = 1
  omega

variable {z : Mat 4}

theorem signature (hz : z.IsSymm) (hu : IsUnit z) (h₀ : z⁻¹ 0 0 < 0)
    (hW : (spatial z⁻¹).PosDef) :
    negativeIndex z = 1 ∧ positiveIndex z = 3 ∧ z 0 0 < 0 ∧ (spatial z).PosDef := by
  have hs := timeSchur_neg h₀ hW
  obtain ⟨hw,hp,hn⟩ := Symmetric.inertia_inverse hz hu
  obtain ⟨hp',hn'⟩ := Symmetric.inertia_congruence z⁻¹
    (shear_unit (-((spatial z⁻¹)⁻¹ *ᵥ row z⁻¹)))
  rw [timeSchur_diagonal hw hW] at hp' hn'
  obtain ⟨hp₀,hn₀⟩ := diagonal_indices hs hW
  refine ⟨hn.symm.trans (hn'.symm.trans hn₀),hp.symm.trans (hp'.symm.trans hp₀),?_,?_⟩
  · rw [inverse_time_entry hz hu hW]
    exact inv_neg''.mpr hs
  · rw [inverse_spatial_block hz hu h₀ hW]
    exact (schur_positive h₀ hW).inv

theorem signature_counts (hz : z.IsSymm) (hu : IsUnit z) (h₀ : z⁻¹ 0 0 < 0)
    (hW : (spatial z⁻¹).PosDef) :
    let eig := (Matrix.isHermitian_iff_isSymm.mpr hz).eigenvalues
    {i | eig i < 0}.ncard = 1 ∧ {i | 0 < eig i}.ncard = 3 := by
  obtain ⟨hn,hp,_⟩ := signature hz hu h₀ hW
  obtain ⟨hp',hn'⟩ := Symmetric.eigenvalue_counts hz
  exact ⟨hn'.symm.trans hn,hp'.symm.trans hp⟩

theorem Region.signature (K : Region) {z : Sym 4} (hz : z ∈ K.carrier) :
    negativeIndex z.val = 1 ∧ positiveIndex z.val = 3 ∧
      z.val 0 0 < 0 ∧ (spatial z.val).PosDef :=
  Einstein.signature (symm z) (K.unit hz) (K.time hz) (K.positive hz)

end Curvature.Einstein
