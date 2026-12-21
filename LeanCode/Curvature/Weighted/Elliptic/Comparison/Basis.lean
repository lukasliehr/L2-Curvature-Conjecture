import Curvature.Weighted.Elliptic.Comparison.Diagonal

/-!
# Coordinate bases for mixed tensors

For `st:fm016-2:weighted-source` and `st:fd016-2:matrix`, use one
linear identification P of the coordinate space with the fibre.
Changing the orthonormal basis of the coordinate space preserves
the Euclidean length of the complete coefficient array.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

open Harmonic (X)
local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ


namespace Comparison

open Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {a b : ℕ} {L : V ≃ₗ[ℝ] Dual ℝ V} {m M : ℝ} (P : X ≃ₗ[ℝ] V)

theorem isometry (e f : OrthonormalBasis (Fin 3) ℝ X) (T : Tensor V a b) :
    ‖WithLp.toLp 2 (Tensor.components (e.toBasis.map P) a b T)‖ =
      ‖WithLp.toLp 2 (Tensor.components (f.toBasis.map P) a b T)‖ := by
  let B : LinearMap.BilinForm ℝ V :=
    LinearMap.BilinForm.comp (innerₗ X) P.symm.toLinearMap P.symm.toLinearMap
  have hp (v) (hv : v ≠ 0) : 0 < B v v :=
    real_inner_self_pos.mpr ((map_ne_zero_iff P.symm P.symm.injective).mpr hv)
  let R := B.toDual (Tensor.positive_nondegenerate hp)
  have he (c : OrthonormalBasis (Fin 3) ℝ X) (i j : Fin 3) :
      R (c.toBasis.map P i) (c.toBasis.map P j) = if i = j then 1 else 0 := by
    change ⟪P.symm (P (c i)), P.symm (P (c j))⟫ = _
    rw [P.symm_apply_apply,P.symm_apply_apply,c.inner_eq_ite]
  exact (metricNorm_ortho (he e) T).symm.trans (metricNorm_ortho (he f) T)

omit [FiniteDimensional ℝ V] in
theorem diagonalize (hs : ∀ u v, L u v = L v u) (hm : 0 < m) (hmM : m ≤ M)
    (h : ∀ v, m * ‖v‖^2 ≤ L (P v) (P v) ∧ L (P v) (P v) ≤ M * ‖v‖^2) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ X) (l : Fin 3 → ℝ),
      (Matrix.of fun i j => L (P (e i)) (P (e j))) = Matrix.diagonal l ∧
        ∀ i, m ≤ l i ∧ l i ≤ M := by
  let B := LinearMap.BilinForm.comp L.toLinearMap P.toLinearMap P.toLinearMap
  let G := B.toMatrix (e₀).toBasis
  have hg : G.IsSymm := Matrix.IsSymm.ext (fun i j => hs _ _)
  have hc (v w : X) : v.ofLp ⬝ᵥ G *ᵥ w.ofLp = L (P v) (P w) := by
    have he (u : X) : (e₀).toBasis.equivFun.symm u.ofLp = u := by
      apply (e₀).toBasis.equivFun.symm_apply_eq.mpr
      ext i
      simp
    unfold G
    rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec,he,he]
    rfl
  obtain ⟨e,l,hl,he,_⟩ := (positive_matrix_bounds hg hm hmM
    (fun v => by rw [hc]; exact h v)).1
  refine ⟨e,l,?_,hl⟩
  ext i j
  rw [Matrix.of_apply,Matrix.diagonal_apply,← hc,he,dotProduct_smul,smul_eq_mul]
  have hi : (e i).ofLp ⬝ᵥ (e j).ofLp = ⟪e j, e i⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rw [hi,e.inner_eq_ite]
  by_cases hij : i = j <;> simp [hij,Ne.symm]

theorem compare_sq (hs : ∀ u v, L u v = L v u) (hm : 0 < m) (hmM : m ≤ M)
    (h : ∀ v, m * ‖v‖^2 ≤ L (P v) (P v) ∧ L (P v) (P v) ≤ M * ‖v‖^2)
    (T : Tensor V a b) :
    let A := WithLp.toLp 2 (Tensor.components ((e₀).toBasis.map P) a b T)
    m^a * M⁻¹^b * ‖A‖^2 ≤ metricPair L a b T T ∧
      metricPair L a b T T ≤ M^a * m⁻¹^b * ‖A‖^2 := by
  obtain ⟨e,l,he,hl⟩ := diagonalize P hs hm hmM h
  dsimp only
  rw [isometry P _ e T]
  exact diagonal_comparison (e := e.toBasis.map P) hs he hm hl T

end Comparison
end Curvature.Weighted.Elliptic
