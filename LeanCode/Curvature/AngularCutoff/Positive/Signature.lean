import Curvature.LinearAlgebra.Inertia
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Orthogonal splitting and signature

The last assertions of `st:fm115-1:positive-matrices`. Diagonal bases of the
two restrictions combine to a diagonal basis of the whole space, and the
signed counts of the weights add. The indices are the maximal dimensions
of definite subspaces and are read off from the eigenvalues of any matrix.
-/

open Matrix Module Set
open LinearMap (BilinForm)
noncomputable section

namespace Curvature.AngularCutoff.Positive

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : BilinForm ℝ V} {W : Submodule ℝ V}

private theorem count_sum {α β : Type*} [Finite α] [Finite β] (p : α ⊕ β → Prop) :
    {i | p i}.ncard = {i | p (.inl i)}.ncard + {i | p (.inr i)}.ncard := by
  have he : {i | p i} = Sum.inl '' {i | p (.inl i)} ∪ Sum.inr '' {i | p (.inr i)} := by
    ext (i | i) <;> simp
  rw [he, ncard_union_eq (disjoint_left.mpr (by rintro _ ⟨i, -, rfl⟩ ⟨j, -, h⟩; cases h))
      (toFinite _) (toFinite _), ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

/-- The orthogonal splitting at a subspace with nondegenerate restriction. -/
theorem splitting (hs : ∀ u v, B u v = B v u) (hB : B.Nondegenerate)
    (hW : (B.restrict W).Nondegenerate) :
    IsCompl W (B.orthogonal W) ∧ (B.restrict (B.orthogonal W)).Nondegenerate ∧
    sigPos B.toQuadraticMap = sigPos (B.restrict W).toQuadraticMap +
      sigPos (B.restrict (B.orthogonal W)).toQuadraticMap ∧
    sigNeg B.toQuadraticMap = sigNeg (B.restrict W).toQuadraticMap +
      sigNeg (B.restrict (B.orthogonal W)).toQuadraticMap := by
  have hr : B.IsRefl := fun u v h => by rwa [hs]
  have hc : IsCompl W (B.orthogonal W) := BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    hr hW
  have hn : (B.restrict (B.orthogonal W)).Nondegenerate := by
    refine (BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal hr).mpr ?_
    rw [BilinForm.orthogonal_orthogonal hB hr]
    exact hc.symm
  obtain ⟨b, w, -, hb⟩ := diagonal_form (B.restrict W) (fun u v => hs u v) rfl
  obtain ⟨c, z, -, hz⟩ := diagonal_form (B.restrict (B.orthogonal W)) (fun u v => hs u v) rfl
  let e := (b.prod c).map (Submodule.prodEquivOfIsCompl _ _ hc)
  have hl (i) : e (.inl i) = (b i : V) := by simp [e]
  have hr' (i) : e (.inr i) = (c i : V) := by simp [e]
  have h₀ (i j) : B (b i : V) (c j : V) = 0 := (c j).2 _ (b i).2
  have he (i j) : B (e i) (e j) = if i = j then Sum.elim w z i else 0 := by
    rcases i with i | i <;> rcases j with j | j
    · rw [hl, hl]
      simpa using hb i j
    · rw [hl, hr', h₀]
      simp
    · rw [hl, hr', hs, h₀]
      simp
    · rw [hr', hr']
      simpa using hz i j
  obtain ⟨n₁, p₁⟩ := diagonal_signature hb
  obtain ⟨n₂, p₂⟩ := diagonal_signature hz
  obtain ⟨n, p⟩ := diagonal_signature he
  refine ⟨hc, hn, ?_, ?_⟩
  · rw [p, p₁, p₂]
    exact count_sum _
  · rw [n, n₁, n₂]
    exact count_sum _

/-- The two indices as maximal dimensions, and as eigenvalue counts for the
matrix in an arbitrary basis. -/
theorem indices (B : BilinForm ℝ V) (hs : ∀ u v, B u v = B v u) :
    IsGreatest {r | ∃ W : Submodule ℝ V, finrank ℝ W = r ∧ ∀ v ∈ W, v ≠ 0 → 0 < B v v}
      (sigPos B.toQuadraticMap) ∧
    IsGreatest {r | ∃ W : Submodule ℝ V, finrank ℝ W = r ∧ ∀ v ∈ W, v ≠ 0 → B v v < 0}
      (sigNeg B.toQuadraticMap) ∧
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V),
      ∃ hA : (LinearMap.BilinForm.toMatrix b B).IsHermitian,
        sigPos B.toQuadraticMap = {i | 0 < hA.eigenvalues i}.ncard ∧
        sigNeg B.toQuadraticMap = {i | hA.eigenvalues i < 0}.ncard ∧
        (LinearMap.BilinForm.toMatrix b B).det = ∏ i, hA.eigenvalues i := by
  refine ⟨?_, ?_, fun {ι} _ _ b => ?_⟩
  · convert sigPos_isGreatest B.toQuadraticMap using 5 with r W
    exact and_congr_right fun _ => ⟨fun h v hv => h v v.2 (by simpa using hv),
      fun h v hv h₀ => h ⟨v, hv⟩ (by simpa using h₀)⟩
  · convert sigNeg_isGreatest B.toQuadraticMap using 5 with r W
    exact and_congr_right fun _ => ⟨fun h v hv => neg_pos.mpr (h v v.2 (by simpa using hv)),
      fun h v hv h₀ => neg_pos.mp (h ⟨v, hv⟩ (by simpa using h₀))⟩
  · set A := LinearMap.BilinForm.toMatrix b B
    have hA : A.IsSymm := by
      ext i j
      change LinearMap.BilinForm.toMatrix b B j i = LinearMap.BilinForm.toMatrix b B i j
      rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply, hs]
    have he : QuadraticMap.Equivalent B.toQuadraticMap A.toQuadraticForm' := by
      refine ⟨⟨b.equivFun, fun v => ?_⟩⟩
      rw [Symmetric.quadratic_apply]
      exact (LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b B v v).symm
    obtain ⟨hp, hn⟩ := Symmetric.eigenvalue_counts hA
    exact ⟨isHermitian_iff_isSymm.mpr hA, he.sigPos_eq.trans hp, he.sigNeg_eq.trans hn,
      by simpa using (isHermitian_iff_isSymm.mpr hA).det_eq_prod_eigenvalues⟩

end Curvature.AngularCutoff.Positive
