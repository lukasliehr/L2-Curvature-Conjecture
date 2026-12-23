import Curvature.Coulomb.Restart.Overlap.Tolerance

/-!
# The numerical bound for Fermi continuation

Lemma `st:x3-180:fermi-crossing`. For `C_S, K ≥ 1` put `C_* = 2(2 + C_S^{3/2})` and let
`η_ov = η₀(C_S,K,C_*)` be the tolerance of `st:coulomb-restart:smooth-family:overlap`. The number
`m_fr = min(1, η_ov, γ₀/C_*)/√2` equals `η_ov/√2`, is positive and depends only on `C_S` and `K`.
If `0 ≤ m ≤ m_fr`, then `√2 m ≤ η_ov`.
-/

noncomputable section

namespace Curvature.Coulomb.Overlap

/-- `C_* = 2(2 + C_S^{3/2})`. -/
def crossingConstant (C_S : ℝ) : ℝ := 2 * (2 + C_S ^ (3 / 2 : ℝ))

/-- `η_ov = η₀(C_S,K,C_*)`. -/
def crossingTolerance (C_S K : ℝ) : ℝ := tolerance C_S K (crossingConstant C_S)

/-- `m_fr = min(1, η_ov, γ₀/C_*)/√2`. -/
def frameMass (C_S K : ℝ) : ℝ :=
  min 1 (min (crossingTolerance C_S K) (windowThreshold C_S K / crossingConstant C_S)) / √2

variable {C_S K : ℝ}

theorem crossingConstant_pos (hC : 1 ≤ C_S) : 0 < crossingConstant C_S := by
  have h := Real.rpow_pos_of_pos (zero_lt_one.trans_le hC) (3 / 2 : ℝ)
  unfold crossingConstant
  linarith

/-- **Lemma** `st:x3-180:fermi-crossing`. -/
theorem fermi_crossing (hC : 1 ≤ C_S) (_ : 1 ≤ K) :
    frameMass C_S K = crossingTolerance C_S K / √2 ∧ 0 < frameMass C_S K ∧
      ∀ m, 0 ≤ m → m ≤ frameMass C_S K → √2 * m ≤ crossingTolerance C_S K := by
  have h₀ := crossingConstant_pos hC
  have h₁ : crossingTolerance C_S K ≤ windowThreshold C_S K / crossingConstant C_S :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_left (windowThreshold_pos hC).le h₀
      (by linarith))
  have h₂ : crossingTolerance C_S K ≤ 1 := tolerance_le_half.trans (by norm_num)
  have h₃ : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr two_pos
  have he : frameMass C_S K = crossingTolerance C_S K / √2 := by
    rw [frameMass, min_eq_left h₁, min_eq_right h₂]
  refine ⟨he, he ▸ div_pos (tolerance_pos hC h₀) h₃, fun m _ hm => ?_⟩
  rw [he, le_div_iff₀ h₃] at hm
  rwa [mul_comm]

end Curvature.Coulomb.Overlap
