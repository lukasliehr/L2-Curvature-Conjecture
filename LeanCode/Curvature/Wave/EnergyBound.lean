import Curvature.Wave.IntegratingFactor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From a differential inequality to the cone estimate

The application of Lemma 18.7 in Proposition 18.8 keeps the exact coefficient
of the forcing integral. The interval derivative at either endpoint is
one-sided. No division by the initial energy or forcing occurs.
-/

open Filter MeasureTheory Set Topology

namespace Curvature.Wave

private theorem sqrt_ratio {lam : ℝ} (hl : 0 < lam) :
    1 / 2 * Real.sqrt (2 / lam) = 1 / Real.sqrt (2 * lam) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, one_pow, div_pow, one_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

/-- A continuous energy rate controls each point of the closed prefix. -/
theorem energy_bound {E D G : ℝ → ℝ} {a lam b : ℝ} (hb : 0 ≤ b)
    (hl : 0 < lam) (ha : 0 ≤ a)
    (hD : ContinuousOn D (Icc 0 b))
    (hderiv : ∀ s ∈ Icc 0 b, HasDerivWithinAt E (D s) (Icc 0 b) s)
    (hE : ∀ s ∈ Icc 0 b, 0 ≤ E s) (hG : ContinuousOn G (Icc 0 b))
    (hG₀ : ∀ s ∈ Icc 0 b, 0 ≤ G s)
    (hd : ∀ s ∈ Icc 0 b, D s ≤ 2 * a * E s + Real.sqrt (2 / lam) * G s * Real.sqrt (E s)) :
    Real.sqrt (E b) ≤ Real.exp (a * b) *
      (Real.sqrt (E 0) + (1 / Real.sqrt (2 * lam)) * ∫ s in (0 : ℝ)..b, G s) := by
  have hc : ContinuousOn E (Icc 0 b) := fun s hs => (hderiv s hs).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  let α : ℝ → ℝ := fun _ => a
  let β := fun s => Real.sqrt (2 / lam) * G s
  have hβ : ContinuousOn β (Icc 0 b) := continuousOn_const.mul hG
  have hi : ∀ t ∈ Icc 0 b, E t + 0 ≤ E 0 + ∫ s in (0 : ℝ)..t,
      2 * α s * E s + β s * Real.sqrt (E s) := by
    intro t ht
    have sub : Icc (0 : ℝ) t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
    have hdi : IntervalIntegrable D volume 0 t := (hD.mono sub).intervalIntegrable_of_Icc ht.1
    have hf (x : ℝ) (hx : x ∈ Ioo 0 t) : HasDerivAt E (D x) x :=
      (hderiv x (sub (Ioo_subset_Icc_self hx))).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))
    have hr : ContinuousOn (fun s => 2 * α s * E s + β s * Real.sqrt (E s)) (Icc 0 b) :=
      ((show ContinuousOn (fun _ : ℝ => 2 * a) (Icc 0 b) from continuousOn_const).mul hc).add (hβ.mul hc.sqrt)
    rw [add_zero, ← sub_le_iff_le_add', ← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      ht.1 (hc.mono sub) hf hdi]
    exact intervalIntegral.integral_mono_on ht.1 hdi
      ((hr.mono sub).intervalIntegrable_of_Icc ht.1) (fun x hx => hd x (sub hx))
  have h := integrating_factor (E := E) (Φ := fun _ => 0) (α := α) (β := β) hb
    (hc.aestronglyMeasurable measurableSet_Icc) hE ⟨M, fun t ht => hM (mem_image_of_mem E ht)⟩
    (fun _ _ => le_rfl) (continuousOn_const.integrableOn_compact isCompact_Icc) (fun _ _ => ha)
    (hβ.integrableOn_compact isCompact_Icc) (fun s hs => mul_nonneg (Real.sqrt_nonneg _) (hG₀ s hs))
    hi b (right_mem_Icc.mpr hb)
  unfold α β at h
  rw [add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm b,
    intervalIntegral.integral_const_mul, ← mul_assoc (1 / 2 : ℝ), sqrt_ratio hl] at h
  exact h

end Curvature.Wave
