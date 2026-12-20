import Curvature.Geometry.RicciPolynomial.Bounds

/-!
# Spatial bounds for the coordinate Ricci polynomial

Lemma 17.20, `st:fm019-1:ricci-polynomial-bound`, and the pointwise
spatial comparison in `st:harmonic-a:ricci-identity`. The two bounds
use the same constant. No sign restriction occurs in the first bound.
-/

open Matrix
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.RicciCoordinates

def C_Q : ℝ := (Q_bound_exists 3).choose

theorem C_Q_pos : 0 < C_Q := (Q_bound_exists 3).choose_spec.1

theorem Q_bound (B : Mat 3) (H : Jet 3) :
    ‖Q B H‖ ≤ (C_Q / 3) * ‖B‖^2 * jetNorm H^2 :=
  (Q_bound_exists 3).choose_spec.2 B H

variable {B : Mat 3} {l : ℝ}

theorem Q_bound_of_basis (H : Jet 3) (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (hb : ∀ j, ‖euclideanOperator B (e j)‖ ≤ l⁻¹) :
    ‖Q B H‖ ≤ C_Q * (l^2)⁻¹ * jetNorm H^2 := by
  have he : ‖B‖^2 ≤ 3 * (l^2)⁻¹ := by
    rw [matrix_basis_sum B e]
    calc
      _ ≤ ∑ _ : Fin 3, (l⁻¹)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i) _
      _ = _ := by simp
  apply (Q_bound B H).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left he (div_nonneg C_Q_pos.le (by norm_num))).trans_eq (by ring)

theorem Q_spectral_bound (H : Jet 3) (_hl : 0 < l) (hB : B.IsSymm)
    (hb : ∀ i, (Matrix.isHermitian_iff_isSymm.mpr hB).eigenvalues i ∈ Set.Icc (0:ℝ) l⁻¹) :
    ‖Q B H‖ ≤ C_Q * (l^2)⁻¹ * jetNorm H^2 := by
  let h := Matrix.isHermitian_iff_isSymm.mpr hB
  refine Q_bound_of_basis H h.eigenvectorBasis fun j => ?_
  have he : euclideanOperator B (h.eigenvectorBasis j) =
      h.eigenvalues j • h.eigenvectorBasis j := by
    rw [euclideanOperator_apply, h.mulVec_eigenvectorBasis]
    rfl
  rw [he, norm_smul, h.eigenvectorBasis.orthonormal.1 j, mul_one,
    Real.norm_of_nonneg (hb j).1]
  exact (hb j).2

theorem Q_inverse_bound (H : Jet 3) (hl : 0 < l) (hi : B.det ≠ 0)
    (hb : ∀ v : EuclideanSpace ℝ (Fin 3), l * ‖v‖^2 ≤ v.ofLp ⬝ᵥ B *ᵥ v.ofLp) :
    ‖Q B⁻¹ H‖ ≤ C_Q * (l^2)⁻¹ * jetNorm H^2 := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  refine Q_bound_of_basis H e fun j => ?_
  let v := euclideanOperator B⁻¹ (e j)
  have he : euclideanOperator B v = e j := by
    rw [show v = euclideanOperator B⁻¹ (e j) from rfl, ← euclideanOperator_mul,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hi), euclideanOperator_one]
  have h := hb v
  rw [matrix_form_inner] at h
  have h₀ : B.toEuclideanLin v = e j := he
  rw [h₀] at h
  have h' := h.trans (real_inner_le_norm v (e j))
  rw [e.orthonormal.1 j, mul_one, sq, ← mul_assoc] at h'
  change ‖v‖ ≤ l⁻¹
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · rw [← hv]; exact (inv_pos.mpr hl).le
  rw [← one_div, le_div_iff₀ hl, mul_comm]
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hv

end Curvature.RicciCoordinates
