import Curvature.Parabolic.Fourier.Constants
import Curvature.Parabolic.Conventions.Product
import Curvature.Parabolic.Sobolev.Integer

/-!
# The threshold and the contraction time

Definition `st:parabolic:coefficients` (v). The outer minimum already
contains one. Its inverse-square entries may therefore be capped at
one when their denominator vanishes. The characterization below
drops exactly the zero denominators.
-/

noncomputable section

namespace Curvature.Parabolic.Coefficients

def CH : ℝ := 6 * Real.exp 1

def CA : ℝ := 64 * Real.sqrt (15 * integerCost 4 2) * CE

def δ₀ : ℝ := min (1/2) (1/(8*CH*CA))

theorem CH_pos : 0 < CH := by unfold CH; positivity

theorem CA_pos : 0 < CA := by
  have := integerCost_pos 4 2
  have := CE_pos
  unfold CA
  positivity

theorem δ₀_pos : 0 < δ₀ :=
  lt_min (by norm_num) (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) CH_pos) CA_pos))

theorem δ₀_le_half : δ₀ ≤ 1/2 := min_le_left _ _

theorem δ₀_bound : 8 * CH * CA * δ₀ ≤ 1 :=
  (le_div_iff₀' (mul_pos (mul_pos (by norm_num) CH_pos) CA_pos)).mp (min_le_right _ _)

def R (K : ℝ) := K + 1

def ρ (K : ℝ) := CS * R K

def Λ (Cc K r G : ℝ) := Cc * G * (1+r) * (1+R K)^4

def M (Cc K r G : ℝ) := CH * (K + 2 * CP * Λ Cc K r G * K + 2 * Λ Cc K r G)

def C₂ (Cc K r G : ℝ) := 2 * (CA + 1 + CA * R K) * Λ Cc K r G + CA * CS * R K * G

def inverseSquare (x : ℝ) := if x = 0 then (1:ℝ) else 1/x^2

def Tstar (Cc K r η G : ℝ) :=
  min (min (min 1 η) ((η/CE)^2)) (min (inverseSquare (8 * CH * C₂ Cc K r G))
    (inverseSquare (4 * M Cc K r G)))

theorem inverseSquare_pos (x : ℝ) : 0 < inverseSquare x := by
  unfold inverseSquare
  split
  · exact one_pos
  · positivity

theorem Tstar_pos (Cc K r G : ℝ) {η : ℝ} (hη : 0 < η) : 0 < Tstar Cc K r η G :=
  lt_min (lt_min (lt_min one_pos hη) (sq_pos_of_pos (div_pos hη CE_pos)))
    (lt_min (inverseSquare_pos _) (inverseSquare_pos _))

theorem le_inverseSquare {T : ℝ} (hT : T ≤ 1) (x : ℝ) :
    T ≤ inverseSquare x ↔ x ≠ 0 → T ≤ 1/x^2 := by
  by_cases hx : x = 0 <;> simp [inverseSquare,hx,hT]

theorem le_Tstar {T Cc K r η G : ℝ} :
    T ≤ Tstar Cc K r η G ↔ T ≤ 1 ∧ T ≤ η ∧ T ≤ (η/CE)^2 ∧
      (8 * CH * C₂ Cc K r G ≠ 0 → T ≤ 1/(8 * CH * C₂ Cc K r G)^2) ∧
      (4 * M Cc K r G ≠ 0 → T ≤ 1/(4 * M Cc K r G)^2) := by
  simp only [Tstar,le_min_iff,and_assoc]
  exact and_congr_right fun hT => by simp only [le_inverseSquare hT]

end Curvature.Parabolic.Coefficients
