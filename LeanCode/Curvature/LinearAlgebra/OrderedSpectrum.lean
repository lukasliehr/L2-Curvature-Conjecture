import Curvature.LinearAlgebra.Inertia
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Ordered symmetric spectra and the operator norm

Lemma 27.23 (`st:fm029-2:symmetric-spectrum`). At index `k` a nonzero
vector can be made orthogonal to the eigenvectors strictly before `k`
for the first matrix and strictly after `k` for the second. There are
only `n - 1` conditions, even when either eigenvalue has multiplicity.
The quadratic form of the difference bounds the two eigenvalues on this
common vector.
-/

open Matrix Module
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

noncomputable section

namespace Curvature.Symmetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {A B : Matrix ι ι ℝ}

/-- Any orthonormal diagonalization with nondecreasing eigenvalues.
No choices of eigenvectors in a repeated eigenspace are prescribed. -/
structure OrderedDiagonalization (A : Matrix ι ι ℝ) (n : ℕ) where
  basis : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ ι)
  value : Fin n → ℝ
  ordered : Monotone value
  eigen : ∀ i, A *ᵥ (basis i).ofLp = value i • (basis i).ofLp

/-- Invert the ordering of mathlib's decreasing eigenvalue tuple.
Reindex both vectors and values by the very same permutation. -/
def orderedSpectrum (hA : A.IsSymm) : OrderedDiagonalization A (Fintype.card ι) :=
  let h := Matrix.isHermitian_iff_isSymm.mpr hA
  let c : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e := c.symm.trans Fin.revPerm
  { basis := h.eigenvectorBasis.reindex e
    value := fun i => h.eigenvalues (e.symm i)
    ordered := by
      intro i j hij
      change h.eigenvalues₀ (c.symm (c i.rev)) ≤ h.eigenvalues₀ (c.symm (c j.rev))
      rw [c.symm_apply_apply, c.symm_apply_apply]
      exact h.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)
    eigen := fun i => by
      rw [OrthonormalBasis.reindex_apply]
      exact h.mulVec_eigenvectorBasis _ }

namespace OrderedDiagonalization

theorem indices (a : OrderedDiagonalization A n) :
    positiveIndex A = {i | 0 < a.value i}.ncard ∧
    negativeIndex A = {i | a.value i < 0}.ncard :=
  eigenbasis_indices a.basis a.value a.eigen

/-- Expand the quadratic form, retaining every index. -/
theorem rayleigh (a : OrderedDiagonalization A n) (x : EuclideanSpace ℝ ι) :
    ⟪x, toLpLin 2 2 A x⟫ = ∑ i, a.value i * ⟪a.basis i, x⟫ ^ 2 := by
  have he (i : Fin n) : toLpLin 2 2 A (a.basis i) = a.value i • a.basis i := by
    rw [toLpLin_apply, a.eigen, WithLp.toLp_smul, WithLp.toLp_ofLp]
  calc
    _ = ⟪x, toLpLin 2 2 A (∑ i, ⟪a.basis i, x⟫ • a.basis i)⟫ := by
      rw [a.basis.sum_repr']
    _ = _ := by
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, he, real_inner_smul_right, real_inner_smul_right, real_inner_comm x]
      ring

theorem lower (a : OrderedDiagonalization A n) (k : Fin n) {x : EuclideanSpace ℝ ι}
    (hx : ∀ j < k, ⟪a.basis j, x⟫ = 0) :
    a.value k * ‖x‖ ^ 2 ≤ ⟪x, toLpLin 2 2 A x⟫ := by
  rw [a.rayleigh, ← a.basis.sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases lt_or_ge i k with h | h
  · simp [hx i h]
  · exact mul_le_mul_of_nonneg_right (a.ordered h) (sq_nonneg _)

theorem upper (a : OrderedDiagonalization A n) (k : Fin n) {x : EuclideanSpace ℝ ι}
    (hx : ∀ j > k, ⟪a.basis j, x⟫ = 0) :
    ⟪x, toLpLin 2 2 A x⟫ ≤ a.value k * ‖x‖ ^ 2 := by
  rw [a.rayleigh, ← a.basis.sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases le_or_gt i k with h | h
  · exact mul_le_mul_of_nonneg_right (a.ordered h) (sq_nonneg _)
  · simp [hx i h]

omit [DecidableEq ι] in
/-- The kernel of these `n-1` linear equations is nontrivial. -/
private theorem common_vector (a : OrderedDiagonalization A n)
    (b : OrderedDiagonalization B n) (k : Fin n) :
    ∃ x : EuclideanSpace ℝ ι, x ≠ 0 ∧
      (∀ j < k, ⟪a.basis j, x⟫ = 0) ∧ (∀ j > k, ⟪b.basis j, x⟫ = 0) := by
  let u (j : {i : Fin n // i ≠ k}) := if j.val < k then a.basis j.val else b.basis j.val
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] {i : Fin n // i ≠ k} → ℝ :=
    LinearMap.pi fun j => (innerSL ℝ (u j)).toLinearMap
  have h : ¬ Function.Injective L := by
    intro hi
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    rw [finrank_eq_card_basis a.basis.toBasis, finrank_pi] at hl
    exact (Fintype.card_subtype_lt (p := fun i => i ≠ k) (x := k) (not_not.mpr rfl)).not_ge hl
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨x, hL, hx⟩ := h
  have he (j : {i : Fin n // i ≠ k}) : ⟪u j, x⟫ = 0 := congrFun hL j
  refine ⟨x, hx, fun i hi => ?_, fun i hi => ?_⟩
  · simpa only [u, if_pos hi] using he ⟨i, hi.ne⟩
  · simpa only [u, if_neg hi.not_gt] using he ⟨i, hi.ne'⟩

private theorem value_sub_le (a : OrderedDiagonalization A n)
    (b : OrderedDiagonalization B n) (k : Fin n) :
    a.value k - b.value k ≤ ‖A - B‖ := by
  obtain ⟨x, hx, ha, hb⟩ := common_vector a b k
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hx) 2)
  calc
    _ = a.value k * ‖x‖ ^ 2 - b.value k * ‖x‖ ^ 2 := sub_mul ..
    _ ≤ ⟪x, toLpLin 2 2 A x⟫ - ⟪x, toLpLin 2 2 B x⟫ :=
      sub_le_sub (a.lower k ha) (b.upper k hb)
    _ = ⟪x, toLpLin 2 2 (A - B) x⟫ := by rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    _ ≤ ‖x‖ * ‖toLpLin 2 2 (A - B) x‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖x‖ * (‖A - B‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((A - B).l2_opNorm_mulVec x) (norm_nonneg _)
    _ = _ := by ring

/-- **Lemma 27.23** (`st:fm029-2:symmetric-spectrum`), the perturbation
inequality for every ordered list with multiplicity. -/
theorem perturbation (a : OrderedDiagonalization A n)
    (b : OrderedDiagonalization B n) (k : Fin n) :
    |a.value k - b.value k| ≤ ‖A - B‖ := by
  rw [abs_le]
  exact ⟨by linarith only [b.value_sub_le a k, norm_sub_rev A B], a.value_sub_le b k⟩

theorem values_unique (a b : OrderedDiagonalization A n) : a.value = b.value := by
  funext k
  simpa only [sub_self, norm_zero, abs_nonpos_iff, sub_eq_zero] using a.perturbation b k

end OrderedDiagonalization

/-! ## Preservation of the two signs -/

open Filter
open scoped Topology

/-- Return to the fixed indexing used in the sign counts. The reindexing
permutation is independent of the matrix. -/
theorem eigenvalue_perturbation (hA : A.IsSymm) (hB : B.IsSymm) (i : ι) :
    |(isHermitian_iff_isSymm.mpr hA).eigenvalues i -
      (isHermitian_iff_isSymm.mpr hB).eigenvalues i| ≤ ‖A - B‖ := by
  let c : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let e := c.symm.trans Fin.revPerm
  have h := (orderedSpectrum hA).perturbation (orderedSpectrum hB) (e i)
  change |(isHermitian_iff_isSymm.mpr hA).eigenvalues (e.symm (e i)) -
    (isHermitian_iff_isSymm.mpr hB).eigenvalues (e.symm (e i))| ≤ ‖A - B‖ at h
  rwa [e.symm_apply_apply] at h

theorem eventually_same_sign (hA : A.IsSymm) (hu : IsUnit A) :
    ∀ᶠ B in 𝓝 A, ∀ hB : B.IsSymm, ∀ i,
      (0 < (isHermitian_iff_isSymm.mpr hB).eigenvalues i ↔
         0 < (isHermitian_iff_isSymm.mpr hA).eigenvalues i) ∧
      ((isHermitian_iff_isSymm.mpr hB).eigenvalues i < 0 ↔
         (isHermitian_iff_isSymm.mpr hA).eigenvalues i < 0) := by
  let a := (isHermitian_iff_isSymm.mpr hA).eigenvalues
  have hn (i : ι) : a i ≠ 0 := (inverse_eigenbasis hA hu i).1
  have hs : ∀ᶠ B in 𝓝 A, ∀ i, ‖A - B‖ < |a i| := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun B => ‖A - B‖) := (continuous_const.sub continuous_id).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using abs_pos.mpr (hn i)))
  filter_upwards [hs] with B h hB i
  have hl := lt_of_le_of_lt (eigenvalue_perturbation hA hB i) (h i)
  change |a i - _| < |a i| at hl
  change (_ ↔ 0 < a i) ∧ (_ ↔ a i < 0)
  rw [abs_lt] at hl
  rcases (hn i).lt_or_gt with hi | hi
  · rw [abs_of_neg hi] at hl
    have hneg : (isHermitian_iff_isSymm.mpr hB).eigenvalues i < 0 := by linarith
    simp [hi, hneg, hi.not_gt, hneg.not_gt]
  · rw [abs_of_pos hi] at hl
    have hpos : 0 < (isHermitian_iff_isSymm.mpr hB).eigenvalues i := by linarith
    simp [hi, hpos, hi.not_gt, hpos.not_gt]

theorem eventually_same_indices (hA : A.IsSymm) (hu : IsUnit A) :
    ∀ᶠ B in 𝓝 A, B.IsSymm →
      positiveIndex B = positiveIndex A ∧ negativeIndex B = negativeIndex A := by
  filter_upwards [eventually_same_sign hA hu] with B h hB
  rw [(eigenvalue_counts hB).1, (eigenvalue_counts hA).1,
    (eigenvalue_counts hB).2, (eigenvalue_counts hA).2]
  exact ⟨congrArg Set.ncard (Set.ext fun i => (h hB i).1),
    congrArg Set.ncard (Set.ext fun i => (h hB i).2)⟩

/-- Local constancy on the space of invertible symmetric matrices. -/
theorem signature_locally_constant (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsLocallyConstant (fun A : {A : Matrix ι ι ℝ // A.IsSymm ∧ IsUnit A} =>
      (positiveIndex A.val, negativeIndex A.val)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun A => ?_
  have h := eventually_same_indices A.property.1 A.property.2
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with B hb
  exact Prod.ext (hb B.property.1).1 (hb B.property.1).2

/-- Positive definiteness is open relative to the symmetric matrices. -/
theorem isOpen_posDef (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsOpen {A : {A : Matrix ι ι ℝ // A.IsSymm} | A.val.PosDef} := by
  refine isOpen_iff_mem_nhds.mpr fun A hA => ?_
  change A.val.PosDef at hA
  have h := eventually_same_sign A.property hA.isUnit
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with B hb
  exact (isHermitian_iff_isSymm.mpr B.property).posDef_iff_eigenvalues_pos.mpr
    fun i => (hb B.property i).1.mpr (hA.eigenvalues_pos i)

end Curvature.Symmetric
