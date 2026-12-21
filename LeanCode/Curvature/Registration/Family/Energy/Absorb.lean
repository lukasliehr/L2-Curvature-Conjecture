import Curvature.Registration.Family.Energy.Constants

/-!
# Absorbing the three second-form contractions

For `st:fm195-2:strip-energy`. Work with finite real values through
absorption. No division by a data-dependent size or norm occurs.
-/

open Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Registration.Family.Energy

variable {C' M Λ η Z E F V G I a : ℝ} {K : Fin 3 → ℝ}

theorem absorb_value (hΛ : 1 ≤ Λ) (hi : 0 ≤ I) (he : 0 ≤ E)
    (hv : V ≤ √(2 * Λ) * I + 2 * E) :
    V ≤ factor Λ * (I + E) := by
  obtain ⟨hl,hr⟩ := value_factor hΛ
  rw [mul_add]
  exact hv.trans (add_le_add (mul_le_mul_of_nonneg_right hl hi) (mul_le_mul_of_nonneg_right hr he))

private theorem contract_small (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) (threshold C' M))
    (he : 0 ≤ E) (hf : 0 ≤ F) (h₁ : E ≤ Z) (h₂ : F ≤ Z) :
    coefficient C' M * (4*π*η*F + η^2*E) ≤ 2*cutConstant C' M*η*Z := by
  have hp := hη.1
  have hn := (small hM hη).1
  have hc := coefficient_pos C' M
  have hb := cut_pos C' M
  obtain ⟨hbc,hbp⟩ := coefficient_le_cut C' M
  have hl := mul_le_mul (mul_le_mul_of_nonneg_right hbp hp.le) h₂
    hf (mul_nonneg hb.le hp.le)
  have he' : coefficient C' M * η^2 ≤ cutConstant C' M * η :=
    mul_le_mul hbc (by nlinarith only [mul_le_mul_of_nonneg_left hn hp.le])
      (sq_nonneg _) hb.le
  have hr := mul_le_mul he' h₁ he (mul_nonneg hb.le hp.le)
  linarith only [hl,hr]

private theorem bulk_small (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) (threshold C' M))
    (he : 0 ≤ E) (hf : 0 ≤ F) (hg : 0 ≤ G) (h₁ : E ≤ Z) (h₂ : F ≤ Z)
    (ha : a ≤ C' * η)
    (hk : ∀ j, K j ≤ coefficient C' M * (4*π*η*F + η^2*E)) :
    2 * (G + ∑ j, K j) * E + 2 * a * E^2 ≤ 2*G*Z + Z^2/4 := by
  have hz : 0 ≤ Z := he.trans h₁
  have hb := cut_pos C' M
  have hη' := hη.1
  have hk' : (∑ j, K j) ≤ 6 * cutConstant C' M * η * Z := by
    have hl := contract_small hM hη he hf h₁ h₂
    rw [Fin.sum_univ_three]
    linarith only [(hk 0).trans hl,(hk 1).trans hl,(hk 2).trans hl]
  have ha' := ha.trans (mul_le_mul_of_nonneg_right
    ((le_coefficient C' M).1.trans (coefficient_le_cut C' M).1) hη'.le)
  have hl := mul_le_mul (add_le_add_right hk' G) h₁ he (by positivity)
  have hr := mul_le_mul ha' (pow_le_pow_left₀ he h₁ 2) (sq_nonneg _) (by positivity)
  have hi := mul_le_mul_of_nonneg_right (small hM hη).2.2 (sq_nonneg Z)
  linarith only [hl,hr,hi]

private theorem finish (hΛ : 1 ≤ Λ) (hi : 0 ≤ I) (hg : 0 ≤ G)
    (h : Z^2 ≤ 2*Λ*I^2 + 2*G*Z + Z^2/4) :
    2*Z ≤ factor Λ * (I+G) := by
  have hΛ' := zero_lt_one.trans_le hΛ
  have hz : Z^2 ≤ 4*Λ*I^2 + 8*G^2 := by
    linarith only [h,sq_nonneg (Z/2-2*G)]
  have he : Z ≤ 2 * √Λ * I + 3*G := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt hΛ'.le]
    have hn : 0 ≤ √Λ * I * G := by positivity
    linarith only [hz,hn,sq_nonneg G]
  unfold factor
  linarith only [he,hi,show 0 ≤ √Λ*G by positivity]

theorem absorb_energy (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hη : η ∈ Ioc (0:ℝ) (threshold C' M))
    (hi : 0 ≤ I) (he : 0 ≤ E) (hf : 0 ≤ F) (hg : 0 ≤ G) (ha : a ≤ C' * η)
    (hk : ∀ j, K j ≤ coefficient C' M * (4*π*η*F + η^2*E))
    (h : max (E^2) (F^2) ≤ 2*Λ*I^2 + 2 * (G + ∑ j, K j) * E + 2*a*E^2) :
    E + F ≤ factor Λ * (I + G) := by
  let Z := max E F
  have h₁ : E ≤ Z := le_max_left _ _
  have h₂ : F ≤ Z := le_max_right _ _
  have hs : Z^2 ≤ max (E^2) (F^2) := by
    rcases le_total E F with hh|hh
    · rw [show Z = F from max_eq_right hh]
      exact le_max_right _ _
    · rw [show Z = E from max_eq_left hh]
      exact le_max_left _ _
  refine (show E+F ≤ 2*Z by linarith only [h₁,h₂]).trans (finish hΛ hi hg ?_)
  linarith only [hs,h,bulk_small hM hη he hf hg h₁ h₂ ha hk]

end Curvature.Registration.Family.Energy
