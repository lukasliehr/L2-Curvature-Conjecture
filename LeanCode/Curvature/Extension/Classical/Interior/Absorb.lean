import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absorption on nested shells

The bound at the outer shell may depend on the solution. Only its
finiteness enters the proof. Neither the order nor the size of that
outer bound affects the factor one half used for absorption.
-/

open Set

namespace Curvature.Extension.Classical.Interior

theorem absorb {A : ℝ → ℝ} {C E : ℝ} {p : ℕ} (hp : 0 < p)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ A t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, A t ≤ A 1)
    (h : ∀ t s : ℝ, 0 ≤ t → s ≤ 1 → t < s →
      A t ≤ (1/2) * A s + C * ((s-t)^p)⁻¹ * E) :
    A 0 ≤ 3 * C * (4 * p : ℝ) ^ p * E := by
  let D := (fun t => (1-t)^p * A t) '' Ico (0 : ℝ) 1
  have hd : A 0 ∈ D := ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩
  have hD : BddAbove D := by
    refine ⟨A 1, ?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    exact (mul_le_of_le_one_left (hn t ht')
      (pow_le_one₀ (sub_nonneg.mpr ht.2.le) (sub_le_self _ ht.1))).trans (hb t ht')
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hw : (1 - 1 / (4 * p : ℝ)) ^ p ≥ 3/4 := by
    have h₀ : (1 : ℝ) / (4 * p) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (4 * p))) p)
    apply le_of_eq
    field_simp
    ring
  have hstep : sSup D ≤ (2/3) * sSup D + C * (4 * p : ℝ)^p * E := by
    refine csSup_le ⟨_,hd⟩ ?_
    rintro _ ⟨t,ht,rfl⟩
    let s := t + (1-t)/(4*p)
    have ht' : 0 < 1-t := sub_pos.mpr ht.2
    have hts : t < s := lt_add_of_pos_right _ (by positivity)
    have hs : s < 1 := by
      unfold s
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
      exact lt_mul_of_one_lt_right ht' (by linarith)
    have hs₀ := ht.1.trans hts.le
    have hsup : (1-s)^p * A s ≤ sSup D := le_csSup hD ⟨s,⟨hs₀,hs⟩,rfl⟩
    have hw' : 3/4 * (1-t)^p ≤ (1-s)^p := by
      rw [show 1-s = (1-1/(4*p:ℝ)) * (1-t) by unfold s; ring, mul_pow]
      exact mul_le_mul_of_nonneg_right hw (by positivity)
    have hterm : (1-t)^p * ((1/2) * A s) ≤ (2/3) * sSup D := by
      have hh := (mul_le_mul_of_nonneg_right hw' (hn s ⟨hs₀,hs.le⟩)).trans hsup
      linarith
    have herror : (1-t)^p * (C * ((s-t)^p)⁻¹ * E) = C * (4*p:ℝ)^p * E := by
      rw [show s-t = (1-t)/(4*p) by unfold s; ring, div_pow]
      field_simp
    refine le_trans (mul_le_mul_of_nonneg_left (h t s ht.1 hs.le hts) (by positivity)) ?_
    rw [mul_add, herror]
    exact add_le_add_left hterm _
  exact (le_csSup hD hd).trans (by linarith)

end Curvature.Extension.Classical.Interior
