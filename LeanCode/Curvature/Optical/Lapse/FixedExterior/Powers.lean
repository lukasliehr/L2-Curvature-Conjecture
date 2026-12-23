import Curvature.Optical.Lapse.FixedExterior.Words
import Curvature.Calculus.CoordinateProducts.Local

/-!
# Uniform derivatives of small powers

`st:fd133-1:small-powers`. The product formula writes a derivative of `β^m` as a sum over
the assignments of the positions to the `m` factors. A factor which receives `i` positions costs
`(κ/2)(2K/κ)^i`. The number of assignments grows like a power of `m`, which is absorbed by `2^{-m}`.
-/

open Finset Set
open scoped ContDiff Topology

noncomputable section

namespace Curvature.Optical.Lapse.FixedExterior
open Sobolev Mixed

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (Domain d)}

theorem sum_multiplicity (l : List (Fin d)) : ∑ i, multiplicity l i = l.length := by
  have h := (coordinateDirections_perm l).length_eq
  rw [List.length_map, coordinateDirections_length] at h
  exact h.symm

/-- The derivative along a word depends only on the multi-index of the word. -/
theorem word_index {f : Domain d → E} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U)
    {l : List (Fin d)} (hl : l.length ≤ k) :
    EqOn (directional (l.map axis) f) (derivs axis (multiplicity l) f) U := by
  rw [derivs_axis]
  exact directional_perm hU hf (by simpa using hl) (coordinateDirections_perm l)

/-- Bounds for all multi-indices are bounds for all words. -/
theorem word_bound {f : Domain d → E} (hU : IsOpen U) (hf : ContDiffOn ℝ k f U) {a : ℕ} {C : ℝ}
    {x : Domain d} (hx : x ∈ U)
    (h : ∀ ν : MultiIndex d, a ≤ ∑ i, ν i → ∑ i, ν i ≤ k → ‖derivs axis ν f x‖ ≤ C)
    {l : List (Fin d)} (ha : a ≤ l.length) (hl : l.length ≤ k) :
    ‖directional (l.map axis) f x‖ ≤ C := by
  rw [word_index hU hf hl hx]
  exact h _ (by rwa [sum_multiplicity]) (by rwa [sum_multiplicity])

theorem derivs_word (γ : MultiIndex d) (f : Domain d → E) :
    derivs axis γ f = directional ((word γ).map axis) f := rfl

theorem word_length (γ : MultiIndex d) : (word γ).length = ∑ i, γ i := by
  rw [← sum_multiplicity, multiplicity_word]

theorem fourth_power (m : ℕ) : (m:ℝ)^4 ≤ 21 * 2^m := by
  have h : m^4 ≤ 21 * 2^m := by
    rcases Nat.lt_or_ge m 6 with hm | hm
    · interval_cases m <;> norm_num
    · induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h1 : (m+1)^4 ≤ 2 * m^4 := by
          have h2 : 6 * (m+1) ≤ 7 * m := by omega
          have h3 : (6 * (m+1))^4 ≤ (7 * m)^4 := Nat.pow_le_pow_left h2 4
          rw [mul_pow, mul_pow] at h3
          omega
        calc (m+1)^4 ≤ 2 * m^4 := h1
          _ ≤ 2 * (21 * 2^m) := Nat.mul_le_mul_left 2 ih
          _ = 21 * 2^(m+1) := by ring
  exact_mod_cast h

theorem small_power {j : ℕ} (hj : j ≤ 4) (m : ℕ) : (m:ℝ)^j ≤ 22 * 2^m := by
  have h2 : (1:ℝ) ≤ 2^m := one_le_pow₀ one_le_two
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine (pow_le_one₀ (by simp) (by simp)).trans ?_
    norm_num
  · have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have := (pow_le_pow_right₀ h1 hj).trans (fourth_power m)
    linarith

/-- The derivatives of a power along a word at one point. -/
theorem power_word {β : Domain d → ℝ} (hU : IsOpen U) (hβ : ContDiffOn ℝ 4 β U) {x : Domain d}
    (hx : x ∈ U) {K κ : ℝ} (hκ : 0 < κ) (hK : κ/2 ≤ K) (h₀ : |β x| ≤ κ/2)
    (h₁ : ∀ l : List (Fin d), 1 ≤ l.length → l.length ≤ 4 →
      |directional (l.map axis) β x| ≤ K) (m : ℕ) {l : List (Fin d)} (hl : l.length ≤ 4) :
    |directional (l.map axis) (fun y => β y^m) x| ≤ 22 * (2*K/κ)^4 * κ^m := by
  have hR : 1 ≤ 2*K/κ := by rw [le_div_iff₀ hκ]; linarith
  have h2 := word_product (𝔸 := ℝ) (f := fun _ : Fin m => β) hU (k := 4) (fun _ => hβ) hl l.get hx
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, List.ofFn_get] at h2
  rw [h2]
  have h3 (σ : Fin l.length → Fin m) :
      |∏ a, directional ((letters l.get σ a).map axis) β x| ≤ (κ/2)^m * (2*K/κ)^4 := by
    have h4 (a : Fin m) : |directional ((letters l.get σ a).map axis) β x| ≤
        κ/2 * (2*K/κ)^(letters l.get σ a).length := by
      rcases Nat.eq_zero_or_pos (letters l.get σ a).length with h | h
      · rw [h, pow_zero, mul_one, List.length_eq_zero_iff.mp h]
        exact h₀
      · refine (h₁ _ h ((letters_length_le _ _ _).trans hl)).trans ?_
        calc K = κ/2 * (2*K/κ)^1 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR h) (half_pos hκ).le
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun a _ => h4 a).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, sum_letters_length]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hl) (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => h3 σ).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  calc (m:ℝ)^l.length * ((κ/2)^m * (2*K/κ)^4) ≤ 22 * 2^m * ((κ/2)^m * (2*K/κ)^4) :=
        mul_le_mul_of_nonneg_right (small_power hl m) (by positivity)
    _ = 22 * (2*K/κ)^4 * κ^m := by
        rw [div_pow κ 2 m]
        field_simp

/-- `st:fd133-1:small-powers`. The constant depends only on `K`. -/
theorem small_powers {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 0 < C ∧
    ∀ {U : Set (Domain d)} {β : Domain d → ℝ}, IsOpen U → ContDiffOn ℝ 4 β U →
      (∀ x ∈ U, |β x| ≤ (1/64)/2) →
      (∀ ν : MultiIndex d, 1 ≤ ∑ i, ν i → ∑ i, ν i ≤ 4 → ∀ x ∈ U, |derivs axis ν β x| ≤ K) →
      ∀ (m : ℕ) (γ : MultiIndex d), ∑ i, γ i ≤ 4 → ∀ x ∈ U,
        |derivs axis γ (fun y => β y^m) x| ≤ C * (1/64)^m := by
  refine ⟨22 * (2*K/(1/64))^4, by positivity, fun hU hβ h₀ h₁ m γ hγ x hx => ?_⟩
  rw [derivs_word]
  exact power_word hU hβ hx (by norm_num) (by linarith) (h₀ x hx)
    (fun l h h' => word_bound hU hβ hx (fun ν a b => h₁ ν a b x hx) h h') m
    (by rwa [word_length])

end Curvature.Optical.Lapse.FixedExterior
