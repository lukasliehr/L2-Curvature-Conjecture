import Curvature.Einstein.Basic

/-!
# The canonical bounded regions of symmetric coefficients

Definition 27.6(3) and Lemma 27.7(3). All matrix distances and bounds
use the Euclidean operator norm. A closed bounded set of pairs of a
matrix and its inverse gives compactness by projection. This also keeps
the inverse out of the closedness test at singular matrices.

See `st:einstein-a:setting`, `st:einstein-a:regions`.
-/

open Filter Matrix Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein

def canonicalSet (Λ : ℝ) : Set (Sym 4) :=
  {z | IsUnit z.val ∧ ‖z.val‖ ≤ Λ ∧ ‖z.val⁻¹‖ ≤ Λ ∧ z.val⁻¹ 0 0 ≤ -Λ⁻¹ ∧
    ∀ v : EuclideanSpace ℝ (Fin 3), Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ spatial z.val⁻¹ *ᵥ v.ofLp}

variable {Λ : ℝ} {z : Sym 4}

theorem mem_canonicalSet :
    z ∈ canonicalSet Λ ↔ IsUnit z.val ∧ ‖z.val‖ ≤ Λ ∧ ‖z.val⁻¹‖ ≤ Λ ∧ z.val⁻¹ 0 0 ≤ -Λ⁻¹ ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ spatial z.val⁻¹ *ᵥ v.ofLp := Iff.rfl

theorem canonicalSet_admissible (hΛ : 0 < Λ) : canonicalSet Λ ⊆ admissible := by
  rintro z ⟨hu,_,_,ht,hp⟩
  have hi := inv_pos.mpr hΛ
  refine ⟨hu,ht.trans_lt (neg_neg_of_pos hi),
    PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
      ((symm z).inv.submatrix Fin.succ)) ?_⟩
  intro v hv
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 v
  have hw : w ≠ 0 := fun he => hv (congrArg WithLp.ofLp he)
  rw [star_trivial]
  exact (mul_pos hi (sq_pos_of_pos (norm_pos_iff.mpr hw))).trans_le (hp w)

theorem canonicalSet_norm_lower (hΛ : 0 < Λ) (hz : z ∈ canonicalSet Λ)
    (v : EuclideanSpace ℝ (Fin 4)) : Λ⁻¹ * ‖v‖ ≤ ‖toLpLin 2 2 z.val v‖ := by
  have he : toLpLin 2 2 z.val⁻¹ (toLpLin 2 2 z.val v) = v := by
    rw [toLpLin_apply,toLpLin_apply,WithLp.ofLp_toLp,mulVec_mulVec,
      nonsing_inv_mul _ (z.val.isUnit_iff_isUnit_det.mp hz.1),one_mulVec,WithLp.toLp_ofLp]
  rw [inv_mul_le_iff₀ hΛ]
  calc
    ‖v‖ = ‖toLpLin 2 2 z.val⁻¹ (toLpLin 2 2 z.val v)‖ := congrArg norm he.symm
    _ ≤ ‖z.val⁻¹‖ * ‖toLpLin 2 2 z.val v‖ := (z.val⁻¹).l2_opNorm_mulVec (toLpLin 2 2 z.val v)
    _ ≤ _ := mul_le_mul_of_nonneg_right hz.2.2.1 (norm_nonneg _)

theorem canonicalSet_mono {Λ' : ℝ} (hΛ : 0 < Λ) (hle : Λ ≤ Λ') :
    canonicalSet Λ ⊆ canonicalSet Λ' := by
  have hi := (inv_le_inv₀ (hΛ.trans_le hle) hΛ).mpr hle
  rintro z ⟨hu,hn,hv,ht,hq⟩
  exact ⟨hu,hn.trans hle,hv.trans hle,ht.trans (neg_le_neg hi),
    fun v => (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans (hq v)⟩

private def constraints (Λ : ℝ) : Set (Sym 4 × Mat 4) :=
  {p | p.1.val * p.2 = 1 ∧ p.2 0 0 ≤ -Λ⁻¹ ∧
    ∀ v : EuclideanSpace ℝ (Fin 3), Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ spatial p.2 *ᵥ v.ofLp}

private theorem closed_constraints (Λ : ℝ) : IsClosed (constraints Λ) := by
  have he : Continuous (fun p : Sym 4 × Mat 4 => p.1.val * p.2) :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_snd
  have ht : Continuous (fun p : Sym 4 × Mat 4 => p.2 0 0) := by fun_prop
  have hs : Continuous (fun p : Sym 4 × Mat 4 => spatial p.2) :=
    continuous_snd.matrix_submatrix _ _
  refine (isClosed_eq he continuous_const).inter
    ((isClosed_le ht continuous_const).inter ?_)
  change IsClosed {p : Sym 4 × Mat 4 | ∀ v : EuclideanSpace ℝ (Fin 3),
    Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ spatial p.2 *ᵥ v.ofLp}
  rw [setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const
    (continuous_const.dotProduct (hs.matrix_mulVec continuous_const))

theorem canonicalSet_compact (Λ : ℝ) : IsCompact (canonicalSet Λ) := by
  let A := closedBall (0 : Sym 4) Λ ×ˢ closedBall (0 : Mat 4) Λ
  have ha : IsCompact A := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have he : canonicalSet Λ = Prod.fst '' (A ∩ constraints Λ) := by
    ext z
    constructor
    · rintro ⟨hu,hn,hi,ht,hp⟩
      refine ⟨(z,z.val⁻¹),⟨⟨?_,?_⟩,mul_nonsing_inv _ (z.val.isUnit_iff_isUnit_det.mp hu),
        ht,hp⟩,rfl⟩
      · rw [mem_closedBall,dist_zero_right]
        exact hn
      · rw [mem_closedBall,dist_zero_right]
        exact hi
    · rintro ⟨⟨z,w⟩,⟨⟨hz,hw⟩,he,ht,hp⟩,rfl⟩
      have hm : z.val * w = 1 := he
      rw [mem_canonicalSet,inv_eq_right_inv hm]
      rw [mem_closedBall,dist_zero_right] at hz hw
      exact ⟨IsUnit.of_mul_eq_one _ hm,hz,hw,ht,hp⟩
  rw [he]
  exact (ha.inter_right (closed_constraints Λ)).image continuous_fst

theorem canonicalSet_closed (Λ : ℝ) : IsClosed (canonicalSet Λ) :=
  (canonicalSet_compact Λ).isClosed

theorem canonicalSet_bounded (Λ : ℝ) : Bornology.IsBounded (canonicalSet Λ) :=
  (canonicalSet_compact Λ).isBounded

theorem eta_mul_self : eta.val * eta.val = 1 := by
  simp only [eta,symmetric,diagonal_mul_diagonal]
  ext i j
  by_cases hi : i = 0 <;> simp [hi,diagonal_apply,Matrix.one_apply]

theorem eta_unit : IsUnit eta.val := IsUnit.of_mul_eq_one _ eta_mul_self

theorem eta_inv : eta.val⁻¹ = eta.val := inv_eq_right_inv eta_mul_self

theorem eta_time : eta.val⁻¹ 0 0 = -1 := by rw [eta_inv]; simp [eta,symmetric]

theorem eta_spatial : spatial eta.val⁻¹ = 1 := by
  rw [eta_inv]
  ext i j
  simp [spatial,eta,symmetric,diagonal_apply,Matrix.one_apply]

theorem eta_norm : ‖eta.val‖ = 1 := by
  let v : Fin 4 → ℝ := fun i => if i = 0 then -1 else 1
  change ‖Matrix.diagonal v‖ = 1
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) ?_
  · by_cases hi : i = 0 <;> simp [v,hi]
  · simpa [v] using norm_le_pi_norm v 0

theorem eta_quadratic (v : EuclideanSpace ℝ (Fin 3)) :
    v.ofLp ⬝ᵥ spatial eta.val⁻¹ *ᵥ v.ofLp = ‖v‖^2 := by
  rw [eta_spatial,one_mulVec,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]

theorem eta_mem (hΛ : 1 ≤ Λ) : eta ∈ canonicalSet Λ := by
  have hi := inv_le_one_of_one_le₀ hΛ
  refine ⟨eta_unit,eta_norm.trans_le hΛ,by rw [eta_inv,eta_norm]; exact hΛ,
    eta_time.trans_le (neg_le_neg hi),fun v => ?_⟩
  rw [eta_quadratic]
  exact mul_le_of_le_one_left (sq_nonneg _) hi

def canonical (hΛ : 1 ≤ Λ) : Region :=
  ⟨canonicalSet Λ,⟨eta,eta_mem hΛ⟩,canonicalSet_compact Λ,canonicalSet_admissible
    (zero_lt_one.trans_le hΛ)⟩

def etaRegion : Region :=
  ⟨{eta},singleton_nonempty _,isCompact_singleton,
    singleton_subset_iff.mpr (canonicalSet_admissible zero_lt_one (eta_mem le_rfl))⟩

end Curvature.Einstein
