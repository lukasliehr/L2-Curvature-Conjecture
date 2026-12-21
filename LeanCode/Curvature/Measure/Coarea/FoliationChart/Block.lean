import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

/-!
# Block elimination in adapted coordinates

`st:coarea:block`. Index the normal and free coordinates by a disjoint
sum, as in the two factors of the model splitting. The Schur complement
uses the invertible block on the free coordinates.
-/

open Matrix
open scoped Matrix
noncomputable section

namespace Curvature.Coarea

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {W : Matrix κ ι ℝ} {Q : Matrix κ κ ℝ}

/-- The whole inverse formula also holds with independent off-diagonal
blocks. The symmetric case uses `B = Wᵀ`. -/
theorem inverse_blocks (hQ : IsUnit Q) (hG : IsUnit (fromBlocks A B W Q)) :
    let S := A - B * Q⁻¹ * W
    IsUnit S ∧ (fromBlocks A B W Q).det = Q.det * S.det ∧
    (fromBlocks A B W Q)⁻¹ =
      fromBlocks S⁻¹ (-(S⁻¹ * B * Q⁻¹)) (-(Q⁻¹ * W * S⁻¹))
        (Q⁻¹ + Q⁻¹ * W * S⁻¹ * B * Q⁻¹) := by
  letI := hQ.invertible
  letI := hG.invertible
  letI := invertibleOfFromBlocks₂₂Invertible A B W Q
  have he := invOf_fromBlocks₂₂_eq A B W Q
  have hs := isUnit_fromBlocks_iff_of_invertible₂₂.mp hG
  have hd := det_fromBlocks₂₂ A B W Q
  simp only [invOf_eq_nonsing_inv] at he hs hd
  exact ⟨hs,hd,he⟩

theorem block_elimination (hQ : IsUnit Q) (hG : IsUnit (fromBlocks A Wᵀ W Q)) :
    let S := A - Wᵀ * Q⁻¹ * W
    let G := fromBlocks A Wᵀ W Q
    IsUnit S ∧ G.det = Q.det * S.det ∧ G⁻¹.toBlocks₁₁ = S⁻¹ := by
  obtain ⟨hs,hd,he⟩ := inverse_blocks hQ hG
  refine ⟨hs,hd,?_⟩
  rw [he]
  rfl

end Curvature.Coarea
