import Curvature.Wave.ReductionCoefficients.Spatial
import Curvature.Wave.ReductionCoefficients.Block

/-!
# Uniform coefficients on an arbitrary subset

Lemma 18.11(5) (`st:wave:coefficients`). The lapse upper bound is
positive by nonemptiness alone. No compactness, measurability or
attainment is needed for either block bound.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} (M : CoordinateMetric d)

theorem uniform_coercivity {P : Set (Point d)} (hne : P.Nonempty)
    (hsub : P ⊆ M.domain.carrier) (hs : ∀ p ∈ P, Spacelike (M.g p))
    (ht : ∀ p ∈ P, Timelike (M.g p))
    {ρ₀ N h₀ δ : ℝ} (hρ₀ : 0 < ρ₀) (hh₀ : 0 < h₀) (hδ : 0 < δ)
    (hρ : ∀ p ∈ P, ρ₀ ≤ ρ (M.g p)) (hn : ∀ p ∈ P, n (M.g p) ≤ N)
    (hh : ∀ p ∈ P, ∀ v : Eucl d,
      h₀ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (spatial (M.g p))⁻¹ *ᵥ v.ofLp)
    (hshift : ∀ p ∈ P, δ ≤ 1 - (n (M.g p) ^ 2)⁻¹ * shiftSq (M.g p)) :
    let l := min 1 (min (ρ₀ / N ^ 2) (ρ₀ * δ * h₀))
    0 < l ∧
    (∀ p ∈ P, ∀ m : ℕ, ∀ x : State d m, l * ‖x‖^2 ≤ ⟪x,block (M.g p) m x⟫) ∧
    ∀ A C : ℝ, (∀ p ∈ P, a (M.g p) ≤ A) → (∀ p ∈ P, ‖c (M.g p)‖ ≤ C) →
      ∀ p ∈ P, ∀ m : ℕ, ∀ x : State d m, ⟪x,block (M.g p) m x⟫ ≤ max 1 (max A C) * ‖x‖^2 := by
  intro l
  obtain ⟨p₀,hp₀⟩ := hne
  have hN := (lapse_pos (M.lorentz p₀ (hsub hp₀)) (hs p₀ hp₀)).trans_le (hn p₀ hp₀)
  refine ⟨lt_min zero_lt_one (lt_min (div_pos hρ₀ (sq_pos_of_pos hN))
    (mul_pos (mul_pos hρ₀ hδ) hh₀)),fun p hp m x => ?_,fun A C ha hc p hp m x => ?_⟩
  · have hG := M.lorentz p (hsub hp)
    have hS := hs p hp
    have H := lapse_pos hG hS
    refine block_lower (min_le_left _ _) ((min_le_right _ _).trans
      ((min_le_left _ _).trans ?_)) (fun v => ?_) x
    · rw [div_eq_mul_inv,a_eq hG hS]
      exact mul_le_mul (hρ p hp) ((inv_le_inv₀ (sq_pos_of_pos hN) (sq_pos_of_pos H)).mpr
        (pow_le_pow_left₀ H.le (hn p hp) 2)) (by positivity) (density_pos hG).le
    · refine (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg ‖v‖)).trans ?_
      rw [mul_assoc (ρ₀ * δ)]
      exact (mul_le_mul (mul_le_mul (hρ p hp) (hshift p hp) hδ.le (density_pos hG).le)
        (hh p hp v) (mul_nonneg hh₀.le (sq_nonneg _))
        (mul_pos (density_pos hG) (factor_pos hG hS (ht p hp))).le).trans (c_lower hG hS v.ofLp)
  · exact block_upper (le_max_left _ _)
      ((ha p hp).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((hc p hp).trans ((le_max_right _ _).trans (le_max_right _ _))) x

end Curvature.Wave.CoordinateMetric
