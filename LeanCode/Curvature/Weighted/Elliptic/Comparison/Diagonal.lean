import Curvature.Harmonic.TensorComparison
import Curvature.Geometry.Bochner.Norm

/-!
# Elliptic estimates for mixed tensors

For `st:fm016-2:weighted-source` and `st:fd016-2:matrix`, diagonalize
the form in an orthonormal basis of the coordinate space. Each upper
slot contributes an eigenvalue, and each lower slot its reciprocal.
The products are empty on the corresponding scalar factors.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "e₀" => EuclideanSpace.basisFun (Fin 3) ℝ


namespace Comparison

open Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b : ℕ} {e : Basis (Fin 3) ℝ V} {L : V ≃ₗ[ℝ] Dual ℝ V} {l : Fin 3 → ℝ}
    {m M : ℝ}

theorem diagonal_pair (hs : ∀ u v, L u v = L v u)
    (he : (Matrix.of fun i j => L (e i) (e j)) = Matrix.diagonal l)
    (hl : ∀ i, 0 < l i) (T : Tensor V a b) :
    metricPair L a b T T = ∑ i, Tensor.components e a b T i ^ 2 *
      ((∏ k, l (i.1 k)) * ∏ k, (l (i.2 k))⁻¹) := by
  have hi : (Matrix.diagonal l)⁻¹ = Matrix.diagonal (fun i => (l i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [fun i => (hl i).ne']
  have hk (i j : Tensor.Index (Fin 3) a b) :
      ((∏ k, Matrix.diagonal l (i.1 k) (j.1 k)) *
        ∏ k, Matrix.diagonal (fun t => (l t)⁻¹) (i.2 k) (j.2 k)) =
        if i = j then ((∏ k, l (i.1 k)) * ∏ k, (l (i.2 k))⁻¹) else 0 := by
    simp only [Matrix.diagonal_apply,Fintype.prod_ite_zero,← funext_iff,Prod.ext_iff]
    by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [h₁,h₂]
  rw [metricPair_components e L hs]
  simp only [he,hi,hk,mul_ite,mul_zero,Fintype.sum_ite_eq,sq]

theorem slot_weight (hm : 0 < m) (hl : ∀ i, m ≤ l i ∧ l i ≤ M)
    (i : Tensor.Index (Fin 3) a b) :
    m^a * M⁻¹^b ≤ (∏ k, l (i.1 k)) * (∏ k, (l (i.2 k))⁻¹) ∧
    (∏ k, l (i.1 k)) * (∏ k, (l (i.2 k))⁻¹) ≤ M^a * m⁻¹^b := by
  have hp (k) := hm.trans_le (hl k).1
  have hM := (hp 0).trans_le (hl 0).2
  have h₁ : m^a ≤ ∏ k, l (i.1 k) := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => hm.le)
      (fun k _ => (hl (i.1 k)).1)
  have h₂ : (∏ k, l (i.1 k)) ≤ M^a := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun k _ => (hp (i.1 k)).le)
      (fun k _ => (hl (i.1 k)).2)
  have h₃ : M⁻¹^b ≤ ∏ k, (l (i.2 k))⁻¹ := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => (inv_pos.mpr hM).le)
      (fun k _ => (inv_le_inv₀ hM (hp _)).mpr (hl (i.2 k)).2)
  have h₄ : (∏ k, (l (i.2 k))⁻¹) ≤ m⁻¹^b := by
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun k _ => (inv_pos.mpr (hp (i.2 k))).le)
      (fun k _ => (inv_le_inv₀ (hp _) hm).mpr (hl (i.2 k)).1)
  exact ⟨mul_le_mul h₁ h₃ (by positivity) ((pow_nonneg hm.le a).trans h₁),
    mul_le_mul h₂ h₄ ((pow_nonneg (inv_nonneg.mpr hM.le) b).trans h₃) (by positivity)⟩

theorem diagonal_comparison (hs : ∀ u v, L u v = L v u)
    (he : (Matrix.of fun i j => L (e i) (e j)) = Matrix.diagonal l)
    (hm : 0 < m) (hl : ∀ i, m ≤ l i ∧ l i ≤ M) (T : Tensor V a b) :
    let A : EuclideanSpace ℝ (Tensor.Index (Fin 3) a b) := WithLp.toLp 2 (Tensor.components e a b T)
    m^a * M⁻¹^b * ‖A‖^2 ≤ metricPair L a b T T ∧
      metricPair L a b T T ≤ M^a * m⁻¹^b * ‖A‖^2 := by
  intro A
  rw [diagonal_pair hs he (fun i => hm.trans_le (hl i).1),
    EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (slot_weight hm hl i).1 (sq_nonneg _)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (M^a * m⁻¹^b)]
    exact mul_le_mul_of_nonneg_left (slot_weight hm hl i).2 (sq_nonneg _)

end Comparison
end Curvature.Weighted.Elliptic
