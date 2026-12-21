import Curvature.Weighted.Elliptic.Recovery.Weak
import Curvature.Analysis.CalderonZygmund.Localization.Arrays

/-!
# Ellipticity of the density-weighted inverse

For `sc:weighted-elliptic:local-recovery`, keep the explicit bounds
Λ⁻² ≤ w ≤ Λ² and Λ⁻³ I ≤ q ≤ Λ³ I. Matrix directions use the
Frobenius norm throughout.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Matrix Matrix.Norms.Frobenius
open scoped Real RealInnerProductSpace
noncomputable section

namespace Curvature.Weighted.Elliptic

open RicciCoordinates (Mat density)
open Sobolev (classicalGradient)

namespace Recovery

open Geometric (principal)
open Curvature.Elliptic.CZ (contract_le spectral_size mem_Sym_iff)
variable {U V : Region} {K : Set X} {g : X → Mat 3} {Z f u : X → ℝ} {Λ M₁ M₀ : ℝ}
variable {x : X}

theorem order (hΛ : 1 ≤ Λ) : Λ⁻¹ ≤ Λ := (inv_le_one_of_one_le₀ hΛ).trans hΛ

theorem density_bound (hg : Geometric.Metric U g) (hx : x ∈ U) (hΛ : 1 ≤ Λ)
    (hc : ∀ v : X, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ≤ Λ * ‖v‖^2) :
    (Λ^2)⁻¹ ≤ density g x ∧ density g x ≤ Λ^2 := by
  have hp := one_pos.trans_le hΛ
  obtain ⟨hl,hu⟩ := (positive_matrix_bounds (hg.symm hx)
    (inv_pos.mpr hp) (order hΛ) hc).2.1
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [← inv_pow,← pow_mul]
    exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hΛ)
      (by decide : 3 ≤ 2*2)).trans hl
  · apply Real.sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨sq_nonneg _,hu.trans (pow_le_pow_right₀ hΛ (by decide : 3 ≤ 2*2))⟩

theorem elliptic (hg : Geometric.Metric U g) (hx : x ∈ U) (hΛ : 1 ≤ Λ)
    (hc : ∀ v : X, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ g x *ᵥ v.ofLp ≤ Λ * ‖v‖^2) (v : X) :
    (Λ^3)⁻¹ * ‖v‖^2 ≤ ⟪euclideanOperator (principal g x) v,v⟫ ∧
      ⟪euclideanOperator (principal g x) v,v⟫ ≤ Λ^3 * ‖v‖^2 := by
  have hp := one_pos.trans_le hΛ
  obtain ⟨hl,hu⟩ := (positive_matrix_bounds (hg.symm hx)
    (inv_pos.mpr hp) (order hΛ) hc).2.2 v
  obtain ⟨h₁,h₂⟩ := density_bound hg hx hΛ hc
  change _ ≤ ⟪(principal g x).toEuclideanLin v,v⟫ ∧ ⟪(principal g x).toEuclideanLin v,v⟫ ≤ _
  rw [real_inner_comm,← matrix_form_inner,Geometric.principal,Matrix.smul_mulVec,dotProduct_smul,
    smul_eq_mul,show Λ^3 = Λ^2*Λ from pow_succ _ _,mul_inv,mul_assoc,mul_assoc (Λ^2)]
  rw [inv_inv] at hu
  exact ⟨mul_le_mul h₁ hl (by positivity) (hg.one.density_pos hx).le,
    mul_le_mul h₂ hu ((by positivity : 0 ≤ Λ⁻¹ * ‖v‖^2).trans hl) (sq_nonneg _)⟩

theorem metric_direction (hg : ‖classicalGradient g x‖ ≤ M₁) (v : X) :
    ‖fderiv ℝ g x v‖ ≤ M₁ * ‖v‖ := by
  let L := fderiv ℝ g x
  have hh : L v = ∑ i, v i • L (Sobolev.axis i) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul]
  change ‖L v‖ ≤ _
  rw [hh]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖v i‖) (fun i => ‖L (Sobolev.axis i)‖)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_comm (‖classicalGradient g x‖^2),Sobolev.gradient_norm_sq (classicalGradient g x),
    Sobolev.gradient_norm_sq v]
  exact h

theorem trace_bound (A B : Mat 3) : ‖(A * B).trace‖ ≤ ‖A‖ * ‖B‖ := by
  have he := contract_le A Bᵀ
  rw [frobenius_transpose] at he
  simpa only [Curvature.Elliptic.CZ.contract,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.transpose_apply] using he

theorem inverse_norms {A : Mat 3} (hs : A.IsSymm) (hΛ : 1 ≤ Λ)
    (hc : ∀ v : X, Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ Λ * ‖v‖^2) :
    ‖A⁻¹‖ ≤ √3 * Λ ∧ ∀ H : Mat 3, ‖A⁻¹ * H * A⁻¹‖ ≤ Λ^2 * ‖H‖ := by
  have hp := one_pos.trans_le hΛ
  have hi := (spectral_size (mem_Sym_iff.mpr ⟨hs,hc⟩) (inv_pos.mpr hp) (order hΛ)).2
  rw [inv_inv] at hi
  constructor
  · have hh := MatrixBounds.frobenius_le A⁻¹
    rw [Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  · intro H
    have hh : ‖H * A⁻¹‖ ≤ Λ * ‖H‖ := by
      rw [← frobenius_transpose (H * A⁻¹),Matrix.transpose_mul,hs.inv.eq,
        ← frobenius_transpose H]
      exact (MatrixBounds.frobenius_mul _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    rw [Matrix.mul_assoc,sq,mul_assoc]
    exact (MatrixBounds.frobenius_mul _ _).trans (mul_le_mul hi hh (norm_nonneg _) hp.le)

end Recovery
end Curvature.Weighted.Elliptic
