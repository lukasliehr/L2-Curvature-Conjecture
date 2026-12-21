import Curvature.Optical.Lapse.Interval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Free inner trace on a radial interval

For `st:green:end-trace`, integrate the derivative of t h² from
s to the vanishing outer endpoint. Completing the square gives
both the Hardy estimate and a bound on the inner value. There
is no zero condition at the inner endpoint.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Green.Capacity.EndTrace

variable {a b T : ℝ} {h d D : ℝ → ℝ}

def rate (h d : ℝ → ℝ) (t : ℝ) := h t ^ 2 + 2 * t * h t * d t
def energy (D : ℝ → ℝ) (t : ℝ) := t^2 * D t ^ 2

theorem rate_integral (ha : a ≤ T) (hh : ContinuousOn h (Icc a T))
    (hd : ContinuousOn d (Icc a T)) (he : ∀ t ∈ Icc a T, HasDerivAt h (d t) t)
    (ht : h T = 0) :
    IntegrableOn (rate h d) (Icc a T) ∧ (∫ t in Icc a T, rate h d t) = -(a * h a ^ 2) := by
  have hc : ContinuousOn (rate h d) (Icc a T) :=
    (hh.pow 2).add (((continuousOn_const.mul (continuousOn_id' _)).mul hh).mul hd)
  have he' (t) (hy : t ∈ Ioo a T) :
      HasDerivAt (fun x => x * h x ^ 2) (rate h d t) t := by
    convert! (hasDerivAt_id' t).mul ((he t (Ioo_subset_Icc_self hy)).pow 2) using 1
    simp only [rate,Pi.pow_apply]
    ring
  obtain ⟨hi,hj⟩ := Optical.Lapse.interval_ftc ((continuousOn_id' _).mul (hh.pow 2))
    hc he' le_rfl ha le_rfl
  simp only [Pi.mul_apply,Pi.pow_apply] at hj
  exact ⟨hi,by rw [← hj,ht]; ring⟩

theorem radial (ha : 0 < a) (hab : a < b) (hb : b ≤ T)
    (hh : ContinuousOn h (Icc a T)) (hd : ContinuousOn d (Icc a T))
    (hD : ContinuousOn D (Icc a T)) (he : ∀ t ∈ Icc a T, HasDerivAt h (d t) t)
    (hl : ∀ t ∈ Icc a T, |d t| ≤ D t) (ht : h T = 0) :
    (∫ t in Icc a T, h t ^ 2) ≤ 4 * (∫ t in Icc a T, energy D t) ∧
    (∫ t in Icc a b, t^2 * h t ^ 2) ≤
      ((b^2 - a^2)/2) * (∫ t in Icc a T, energy D t) := by
  have haT := hab.le.trans hb
  have hi : IntegrableOn (energy D) (Icc a T) :=
    (((continuousOn_id' _).pow 2).mul (hD.pow 2)).integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc a T)] energy D :=
    .of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd' (t) (ht : t ∈ Icc a T) : (t * d t)^2 ≤ energy D t := by
    rw [energy,mul_pow,← sq_abs (d t)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hl t ht) 2) (sq_nonneg _)
  constructor
  · obtain ⟨hr,hr'⟩ := rate_integral haT hh hd he ht
    have hu := setIntegral_mono_on (s := Icc a T) (hh.pow 2).integrableOn_Icc
      ((hi.const_mul 4).add (hr.const_mul 2)) measurableSet_Icc (fun t hz => by
        change h t^2 ≤ 4 * energy D t + 2 * rate h d t
        unfold rate
        linarith only [sq_nonneg (2 * t * d t + h t),hd' t hz])
    rw [integral_add' (hi.const_mul _) (hr.const_mul _),integral_const_mul,
      integral_const_mul,hr'] at hu
    simp only [Pi.pow_apply] at hu
    linarith only [hu,mul_nonneg ha.le (sq_nonneg (h a))]
  · have hs (s : ℝ) (hs : s ∈ Icc a b) :
        s * h s ^ 2 ≤ ∫ t in Icc a T, energy D t := by
      have sub := Icc_subset_Icc hs.1 (le_refl T)
      obtain ⟨hr,hr'⟩ := rate_integral (hs.2.trans hb) (hh.mono sub) (hd.mono sub)
        (fun _ hx => he _ (sub hx)) ht
      have h₁ := setIntegral_mono_on hr.neg (hi.mono_set sub) measurableSet_Icc (fun t ht => by
        change -rate h d t ≤ energy D t
        unfold rate
        linarith only [sq_nonneg (t * d t + h t),hd' t (sub ht)])
      simp only [Pi.neg_apply] at h₁
      rw [integral_neg,hr',neg_neg] at h₁
      exact h₁.trans (setIntegral_mono_set hi hn sub.eventuallyLE)
    let B := ∫ t in Icc a T, energy D t
    have hu : ContinuousOn (fun t => t^2 * h t^2) (Icc a b) :=
      ((continuousOn_id' _).pow 2).mul ((hh.mono (Icc_subset_Icc_right hb)).pow 2)
    have hv : ContinuousOn (fun t => t * B) (Icc a b) := (continuousOn_id' _).mul continuousOn_const
    refine (setIntegral_mono_on hu.integrableOn_Icc hv.integrableOn_Icc measurableSet_Icc ?_).trans_eq ?_
    · intro t hts
      rw [sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs t hts) (ha.le.trans hts.1)
    · rw [integral_mul_const,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le,
        integral_id]

end Curvature.Green.Capacity.EndTrace
