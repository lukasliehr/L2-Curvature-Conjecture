import Curvature.Calculus.Gronwall

/-!
# Simultaneous growth of finitely many partials

For Lemma 6.36 a common linear bound on the sources propagates
a uniform bound from time zero. We sum the increment bounds before
applying Grönwall, so no spatial integral at a later time is needed.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.ClassicalLapse.NFAtlas

theorem finite_growth {ι : Type*} [Fintype ι] {d W C B : ℝ} (hd : 0 ≤ d)
    (hw : d ≤ W) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (u v : ι → ℝ → ℝ) (s : ℝ → ℝ) (hs : ∀ t, s t = ∑ i, |u i t|)
    (hcont : ContinuousOn s (Icc 0 d))
    (h₀ : ∀ i, |u i 0| ≤ C)
    (h₁ : ∀ i, ∀ t ∈ Icc 0 d, u i t - u i 0 = ∫ y in (0:ℝ)..t, v i y)
    (h₂ : ∀ i, ∀ t ∈ Icc 0 d, |v i t| ≤ B * (1+s t)) :
    ∀ t ∈ Icc 0 d, s t ≤ (1 + Fintype.card ι * C) * Real.exp (Fintype.card ι * B * W) := by
  let f := fun t => 1+s t
  have hf : ContinuousOn f (Icc 0 d) := continuousOn_const.add hcont
  have hn (t) (_ht : t ∈ Icc 0 d) : 0 ≤ f t := by
    unfold f
    rw [hs]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have he (t) (ht : t ∈ Icc 0 d) : f t ≤ (1 + Fintype.card ι * C) +
      (Fintype.card ι * B) * ∫ y in (0:ℝ)..t, f y := by
    have hu (i) : |u i t| ≤ C + B * ∫ y in (0:ℝ)..t, f y := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le
        (f := v i) (g := fun y => B * f y) (μ := volume) ht.1
        (.of_forall fun y hy => h₂ i y ⟨hy.1.le,hy.2.trans ht.2⟩)
        ((continuousOn_const.mul (hf.mono (Icc_subset_Icc le_rfl ht.2))).intervalIntegrable_of_Icc ht.1)
      rw [← h₁ i t ht,Real.norm_eq_abs,intervalIntegral.integral_const_mul] at hh
      linarith only [hh,h₀ i,abs_sub_abs_le_abs_sub (u i t) (u i 0)]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_add,← mul_assoc] at hsum
    exact (add_le_add le_rfl ((hs t).trans_le hsum)).trans_eq (add_assoc _ _ _).symm
  intro t ht
  have hh := Calculus.continuous_gronwall hd (by positivity) (by positivity) hf hn he t ht
  rw [sub_zero] at hh
  exact (le_add_of_nonneg_left zero_le_one).trans (hh.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans hw) (by positivity))) (by positivity)))

end Curvature.ClassicalLapse.NFAtlas
