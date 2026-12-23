import Curvature.Aggregation.CapPacking
import Curvature.Aggregation.Caps

/-!
# Counting caps in a chordal ball

Lemma `st:aggregation:lattice`. The centres of a cap system are `c₀δ`-separated, so the packing
bound on the sphere counts the centres within a chordal distance `ρ` of a given one. At the
distance `ρ = RΛ^{-1/2}` this is the number of centres with `r_{νν'} ≤ R`, and for `R ≥ 1` it is at
most `C_L R²` with `C_L = (1 + 2/(c₀c_*))²`.
-/

open Set
noncomputable section

namespace Curvature.Aggregation

open Angular (Space Sphere)

/-- The constant `C_L = (1 + 2/(c₀c_*))²`. -/
def CapConstants.lattice (κ : CapConstants) : ℝ := (1 + 2 / (κ.c₀ * κ.c)) ^ 2

/-- **Lemma** `st:aggregation:lattice`. The number of centres within the chordal distance `ρ > 0` of
a centre, and the number of centres with scaled separation at most `R ≥ 1`. -/
theorem CapSystem.lattice {κ : CapConstants} {j : ℕ} (K : CapSystem κ j) (ν : Sphere) :
    (∀ ρ : ℝ, 0 < ρ → ((K.Γ.filter fun ν' : Sphere => ‖(ν' : Space) - ν‖ ≤ ρ).card : ℝ) ≤
      (1 + 2 * ρ / (κ.c₀ * κ.δ j)) ^ 2) ∧
    ∀ R : ℝ, 1 ≤ R → ((K.Γ.filter fun ν' : Sphere => K.r ν ν' ≤ R).card : ℝ) ≤
      κ.lattice * R ^ 2 := by
  have hδ := κ.δ_mem j
  have hc := κ.c₀_mem
  have h1 : ∀ ρ : ℝ, 0 < ρ →
      ((K.Γ.filter fun ν' : Sphere => ‖(ν' : Space) - ν‖ ≤ ρ).card : ℝ) ≤
        (1 + 2 * ρ / (κ.c₀ * κ.δ j)) ^ 2 := by
    intro ρ hρ
    refine ((cap_packing.2 (κ.c₀ * κ.δ j) (mul_pos hc.1 hδ.1) ?_ K.Γ fun a ha b hb hab => ?_).2 ν
      ρ hρ.le)
    · nlinarith [hδ.1,hδ.2,hc.1,hc.2]
    · have h2 := K.separated a ha b hb hab
      rwa [Subtype.dist_eq,dist_eq_norm] at h2
  refine ⟨h1,fun R hR => ?_⟩
  have hs : (0:ℝ) < (2^j : ℝ) ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos (by positivity) _
  have hi : (2^j : ℝ) ^ (-(1:ℝ)/2) = ((2^j : ℝ) ^ ((1:ℝ)/2))⁻¹ := by
    rw [neg_div,Real.rpow_neg (by positivity)]
  have h2 : (K.Γ.filter fun ν' : Sphere => K.r ν ν' ≤ R) =
      K.Γ.filter fun ν' : Sphere => ‖(ν' : Space) - ν‖ ≤ R * ((2^j : ℝ) ^ ((1:ℝ)/2))⁻¹ := by
    refine Finset.filter_congr fun ν' _ => ?_
    rw [← div_eq_mul_inv,le_div_iff₀ hs,CapSystem.r,K.ϑ_symm,CapSystem.ϑ,mul_comm]
  have h3 := h1 (R * ((2^j : ℝ) ^ ((1:ℝ)/2))⁻¹) (by positivity)
  rw [h2]
  refine h3.trans ?_
  have h4 : 2 * (R * ((2^j : ℝ) ^ ((1:ℝ)/2))⁻¹) / (κ.c₀ * κ.δ j) = 2 / (κ.c₀ * κ.c) * R := by
    have h5 := κ.c_mem.1.ne'
    have h6 := hc.1.ne'
    rw [CapConstants.δ,hi]
    field_simp
  have h7 : 0 ≤ 2 / (κ.c₀ * κ.c) := div_nonneg zero_le_two (mul_pos hc.1 κ.c_mem.1).le
  rw [h4,CapConstants.lattice,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  nlinarith

end Curvature.Aggregation
