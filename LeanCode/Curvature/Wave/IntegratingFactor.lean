import Curvature.Wave.IntegratingFactor.Primitive

/-!
# An integrating factor for the square root of the energy

The a priori inequality need only hold pointwise. Only the continuous
primitive is regularized. Neither the energy nor the nonnegative defect
is assumed continuous.
-/

open Filter MeasureTheory Set Topology

namespace Curvature.Wave

/-- Lemma 18.7 (`st:wave:integrating-factor`). The energy has a bounded
measurable representative on the given interval. The result uses the actual
values of this representative at every time, including the initial time. -/
theorem integrating_factor {a b : ℝ} (hab : a ≤ b) {E Φ α β : ℝ → ℝ}
    (hE : AEStronglyMeasurable E (volume.restrict (Icc a b)))
    (hE₀ : ∀ t ∈ Icc a b, 0 ≤ E t) (hM : ∃ M, ∀ t ∈ Icc a b, E t ≤ M)
    (hΦ : ∀ t ∈ Icc a b, 0 ≤ Φ t)
    (hα : IntegrableOn α (Icc a b)) (hα₀ : ∀ t ∈ Icc a b, 0 ≤ α t)
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hineq : ∀ t ∈ Icc a b,
      E t + Φ t ≤ E a + ∫ s in a..t, 2 * α s * E s + β s * Real.sqrt (E s)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (E t + Φ t) ≤ Real.exp (∫ s in a..t, α s) *
        (Real.sqrt (E a) + 1 / 2 * ∫ s in a..t, β s) := by
  obtain ⟨M, hM⟩ := hM
  have hh := integrable_energyRate hE hE₀ hM hα hβ
  have bound {δ : ℝ} (hδ : 0 < δ) := regularized_bound hab hE₀ hα hα₀ hβ hβ₀ hh
    (fun s hs => (le_add_of_nonneg_right (hΦ s hs)).trans (hineq s hs)) hδ
  intro t ht
  let f := fun δ : ℝ => Real.exp ((1 + δ) ^ 2 * ∫ s in a..t, α s) *
    (Real.sqrt (E a + δ) + (1 + δ) / 2 * ∫ s in a..t, β s)
  have hc : Continuous f := by unfold f; fun_prop
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.continuousWithinAt
  have hfin : Real.sqrt (E t + Φ t) ≤ f 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (Real.sqrt_le_sqrt ((hineq t ht).trans
      (le_add_of_nonneg_right (le_of_lt hδ)))).trans (bound hδ t ht)
  simpa only [f, add_zero, one_pow, one_mul] using hfin

end Curvature.Wave
