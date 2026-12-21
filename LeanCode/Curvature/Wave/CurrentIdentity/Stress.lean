import Curvature.Wave.LeviCivita

/-!
# Differentiating the scalar stress tensor

For `st:wave:current-identity`, first differentiate the Lorentzian square
of a covector. There are two equal contributions, one from each factor.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Matrix
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d m : ℕ}

def stressVariation (G : Mat m) (A B : Vec m) : Mat m :=
  vecMulVec B A + vecMulVec A B - (B ⬝ᵥ G⁻¹ *ᵥ A) • G

variable {M : CoordinateMetric d} {p : Point d} {i : Fin (d+1)}
    {A : Point d → Vec (d+1)} {B : Vec (d+1)}

theorem HasCovectorD.half_square (h : M.HasCovectorD i A B p) (hp : p ∈ M.domain.carrier) :
    M.domain.HasPartial i (fun q => (A q ⬝ᵥ (M.g q)⁻¹ *ᵥ A q) / 2)
      (B ⬝ᵥ (M.g p)⁻¹ *ᵥ A p) p := by
  have H := (h.pairing (h.raise hp)).div_const 2
  have he := pair_swap (M.lorentz p hp).symm.inv (A p) B
  rw [pair_apply,pair_apply] at he
  simp only [CoordinateMetric.raise,he,← two_mul,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at H
  exact H

theorem HasCovectorD.stress (h : M.HasCovectorD i A B p) (hp : p ∈ M.domain.carrier) :
    M.HasLowerD i (fun q => stress (M.g q) (A q)) (stressVariation (M.g p) (A p) B) p := by
  have hd := (h.half_square hp).smul ((M.smooth 1).has hp i)
  unfold HasCovectorD at h
  have H := (h.outer h).sub hd
  rw [M.compatibility hp] at H
  unfold HasLowerD CoordinateMetric.stress
  convert H using 1
  simp only [stressVariation,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.add_vecMulVec,Matrix.vecMulVec_add,
    Matrix.mulVec_transpose,smul_add]
  abel

theorem stress_has {φ : Point d → ℝ} (h : M.domain.HasOrder 2 φ)
    (hp : p ∈ M.domain.carrier) (i : Fin (d+1)) :
    M.HasLowerD i (M.Q φ)
      (stressVariation (M.g p) (M.differential φ p) (M.hessian φ p i)) p :=
  (hessian_has h hp i).stress hp

end Curvature.Wave.CoordinateMetric
