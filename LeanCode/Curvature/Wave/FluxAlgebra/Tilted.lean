import Curvature.Wave.FluxAlgebra.Causal

/-!
# Comparing future timelike multipliers

Lemma 18.15(2) (`sc:wave:flux-algebra`). Keep the unnormalized spatial
projection of the tilted vector. Its length is zero when the two
multipliers coincide, so no division by this length is used.
-/

open Matrix
open scoped Matrix Real
noncomputable section

namespace Curvature.Wave.CoordinateMetric

variable {d : ℕ} {G : Mat (d+1)} {X Y : Vec (d+1)}

private theorem projection_estimate (h : Lorentz G) (hx : pair G X X = -1)
    (hy : pair G Y Y = -1) (A : Vec (d+1)) :
    let a := -pair G Y X
    let r := √(a^2 - 1)
    |(A ⬝ᵥ project G X Y) * (A ⬝ᵥ X)| ≤ r * pair (stress G A) X X := by
  let a := -pair G Y X
  have ha : 0 ≤ a^2 - 1 := by
    have H := project_nonneg h hx Y
    rw [hy] at H
    unfold a
    linarith
  have ht := project_cauchy h hx (raise G A) Y
  rw [pair_raise h,pair_raise h,pair_raise h,hy] at ht
  change _ ≤ ((A ⬝ᵥ G⁻¹ *ᵥ A) + (A ⬝ᵥ X)^2) * (-1 + pair G Y X^2) at ht
  have hproj : (A ⬝ᵥ project G X Y)^2 ≤
      ((A ⬝ᵥ G⁻¹ *ᵥ A) + (A ⬝ᵥ X)^2) * (a^2 - 1) := by
    rw [project,dotProduct_add,dotProduct_smul,smul_eq_mul,mul_comm (pair G Y X)]
    simpa only [a,neg_sq,sub_eq_neg_add] using ht
  have he : 0 ≤ pair (stress G A) X X := by
    rw [energy_eq hx,covectorSq]
    have hn := (observerInverse_pos h hx).posSemidef.dotProduct_mulVec_nonneg A
    rw [star_trivial] at hn
    positivity
  change _ ≤ √(a^2-1) * _
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) he)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt ha]
  refine (mul_le_mul_of_nonneg_right hproj (sq_nonneg _)).trans ?_
  rw [mul_right_comm,mul_comm _ (a^2-1)]
  refine mul_le_mul_of_nonneg_left ?_ ha
  rw [stress_apply,hx]
  nlinarith only [sq_nonneg (A ⬝ᵥ G⁻¹ *ᵥ A)]

private theorem tilt_constants {a Γ : ℝ} (ha : 1 ≤ a) (hΓ : a ≤ Γ) :
    (2*Γ)⁻¹ ≤ a - √(a^2-1) ∧ a + √(a^2-1) ≤ 2*Γ := by
  have hn : 0 ≤ a^2-1 := by nlinarith
  have hr : √(a^2-1) ≤ a := by
    apply le_of_sq_le_sq _ (by linarith)
    rw [Real.sq_sqrt hn]
    linarith
  have hid : (a + √(a^2-1)) * (a - √(a^2-1)) = 1 := by
    nlinarith only [Real.sq_sqrt hn]
  have hm : a + √(a^2-1) ≤ 2*Γ := by linarith
  exact ⟨(inv_le_iff_one_le_mul₀ (by linarith : 0 < 2*Γ)).mpr
    ((hid.symm.trans_le (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hr))).trans_eq
      (mul_comm _ _)),hm⟩

theorem tilted_flux (h : Lorentz G) (hs : Spacelike G)
    (hx : Future G X) (hu : pair G X X = -1)
    (hy : Future G Y) (hv : pair G Y Y = -1)
    {Γ : ℝ} (hΓ : -pair G Y X ≤ Γ) (A : Vec (d+1)) :
    (2*Γ)⁻¹ * pair (stress G A) X X ≤ pair (stress G A) Y X ∧
      pair (stress G A) Y X ≤ 2*Γ * pair (stress G A) X X := by
  obtain ⟨_,hb,hf⟩ := adapted h hu
  have ha := hf.relative_time hv hb
    (future_pair_strict h hs hy hx (.inl (hv.trans_lt neg_one_lt_zero)))
  obtain ⟨hl,hr⟩ := tilt_constants ha hΓ
  have hq : 0 ≤ pair (stress G A) X X := by
    rw [energy_eq hu,covectorSq_frame h hf hb]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have he : pair (stress G A) Y X = -pair G Y X * pair (stress G A) X X +
      (A ⬝ᵥ project G X Y) * (A ⬝ᵥ X) := by
    rw [stress_apply,stress_apply,hu,project,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  obtain ⟨h₁,h₂⟩ := abs_le.mp (projection_estimate h hu hv A)
  rw [he]
  refine ⟨(mul_le_mul_of_nonneg_right hl hq).trans ?_,le_trans ?_
    (mul_le_mul_of_nonneg_right hr hq)⟩
  · rw [sub_mul,sub_eq_add_neg]
    exact add_le_add_right h₁ _
  · rw [add_mul]
    exact add_le_add_right h₂ _

end Curvature.Wave.CoordinateMetric
