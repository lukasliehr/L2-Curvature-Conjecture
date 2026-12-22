import Curvature.Optical.PositiveMaps.Compact
import Curvature.Optical.PositiveMaps.Derivative
import Curvature.Optical.JetDifference

/-!
# Uniform jets of the normalization maps

Lemma `st:fd094-2:positive-maps`. On the compact comparison set,
the square root stays strictly positive. Both endpoints satisfy
these bounds, including when their momenta point in opposite directions.
-/

open Set
open scoped Matrix.Norms.Frobenius ContDiff
noncomputable section

namespace Curvature.Optical.PositiveMaps
open JetProducts (jet)

set_option synthInstance.maxSize 3072

variable {Λ D : ℝ}

theorem bounded (m : ℕ) (hΛ : 1 ≤ Λ) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ comparison Λ, jet m Φ z ≤ B := by
  obtain ⟨B,hB,h⟩ := JetProducts.compact opened (compact hΛ) (subset hΛ) smooth m
  exact ⟨B,zero_lt_one.trans_le hB,h⟩

theorem difference (m : ℕ) (hΛ : 1 ≤ Λ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {Z₁ Z₀ : X → Input} {w : X}, ContDiffAt ℝ ∞ Z₁ w → ContDiffAt ℝ ∞ Z₀ w →
      Z₁ w ∈ comparison Λ → Z₀ w ∈ comparison Λ →
      jet m Z₁ w ≤ D → jet m Z₀ w ≤ D →
      jet m (Φ ∘ Z₁ - Φ ∘ Z₀) w ≤ C * jet m (Z₁ - Z₀) w := by
  obtain ⟨C,hC,h⟩ := JetProducts.difference opened (compact hΛ) (subset hΛ) smooth m hD
  exact ⟨C,zero_lt_one.trans_le hC,@h⟩

end Curvature.Optical.PositiveMaps
