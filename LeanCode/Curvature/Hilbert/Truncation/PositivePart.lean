import Curvature.Hilbert.Background
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth approximation of a strict positive part

Lemma 6.12, `st:fe006-1:positive-part`. Integrate a smooth monotone
transition across the interval [c,c+ε]. In particular the derivative
is exactly zero at c and exactly one at c+ε.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Hilbert

private def slope (c ε s : ℝ) : ℝ := Real.smoothTransition ((s - c) / ε)

def smoothPositivePart (c ε s : ℝ) : ℝ := ∫ t in c..s, slope c ε t

namespace smoothPositivePart

variable {c ε s : ℝ}

private theorem smooth_slope (c ε : ℝ) : ContDiff ℝ ∞ (slope c ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const ε)

private theorem has_deriv (c ε s : ℝ) : HasDerivAt (smoothPositivePart c ε) (slope c ε s) s := by
  have hm := (smooth_slope c ε).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable _ _)
    (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt

private theorem deriv_eq (c ε : ℝ) : deriv (smoothPositivePart c ε) = slope c ε :=
  funext fun s => (has_deriv c ε s).deriv

theorem smooth (c ε : ℝ) : ContDiff ℝ ∞ (smoothPositivePart c ε) := by
  rw [contDiff_infty_iff_deriv, deriv_eq]
  exact ⟨fun s => (has_deriv c ε s).differentiableAt, smooth_slope c ε⟩

theorem deriv_range (c ε s : ℝ) : deriv (smoothPositivePart c ε) s ∈ Icc (0:ℝ) 1 := by
  rw [deriv_eq]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem deriv_zero (he : 0 < ε) (hs : s ≤ c) : deriv (smoothPositivePart c ε) s = 0 := by
  rw [deriv_eq]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) he.le)

theorem deriv_one (he : 0 < ε) (hs : c + ε ≤ s) : deriv (smoothPositivePart c ε) s = 1 := by
  rw [deriv_eq]
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ he).mpr (by linarith))

theorem second_nonneg (c : ℝ) (he : 0 < ε) (s : ℝ) :
    0 ≤ deriv (deriv (smoothPositivePart c ε)) s := by
  have hm : Monotone (slope c ε) := fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) he.le)
  rw [deriv_eq]
  exact hm.deriv_nonneg

theorem zero_of_le (he : 0 < ε) (hs : s ≤ c) : smoothPositivePart c ε s = 0 := by
  have hz : EqOn (slope c ε) (fun _ => 0) (uIcc c s) := by
    rw [uIcc_of_ge hs]
    intro t ht
    rw [← deriv_eq, deriv_zero he ht.2]
  rw [smoothPositivePart, intervalIntegral.integral_congr hz]
  simp

theorem bounds (he : 0 < ε) (c s : ℝ) :
    0 ≤ smoothPositivePart c ε s ∧ smoothPositivePart c ε s ≤ max (s-c) 0 ∧
      max (s-c) 0 - smoothPositivePart c ε s ≤ ε := by
  rcases le_total s c with hs | hs
  · rw [zero_of_le he hs, max_eq_right (sub_nonpos.mpr hs), sub_self]
    exact ⟨le_rfl, le_rfl, he.le⟩
  rw [max_eq_left (sub_nonneg.mpr hs)]
  have hm := (smooth_slope c ε).continuous
  have hn {t : ℝ} (ht : c ≤ t) : 0 ≤ smoothPositivePart c ε t :=
    intervalIntegral.integral_nonneg ht fun _ _ => Real.smoothTransition.nonneg _
  refine ⟨hn hs, ?_, ?_⟩
  · have hb := intervalIntegral.integral_mono_on hs (hm.intervalIntegrable c s (μ := volume))
      ((continuous_const (y := (1:ℝ))).intervalIntegrable c s)
      fun _ _ => Real.smoothTransition.le_one _
    simpa [intervalIntegral.integral_const, smoothPositivePart] using hb
  · rcases le_total s (c+ε) with h | h
    · linarith [hn hs]
    have h₁ : EqOn (slope c ε) (fun _ => 1) (uIcc (c+ε) s) := by
      rw [uIcc_of_le h]
      intro t ht
      rw [← deriv_eq, deriv_one he ht.1]
    have hb : smoothPositivePart c ε s =
        smoothPositivePart c ε (c+ε) + (s - (c+ε)) := by
      unfold smoothPositivePart
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hm.intervalIntegrable c (c+ε)) (hm.intervalIntegrable (c+ε) s),
        intervalIntegral.integral_congr h₁, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    linarith [hn (show c ≤ c+ε by linarith)]

theorem contraction (c ε s t : ℝ) :
    ‖smoothPositivePart c ε s - smoothPositivePart c ε t‖ ≤ ‖s - t‖ := by
  have hd (x) : ‖deriv (smoothPositivePart c ε) x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (deriv_range c ε x).1]
    exact (deriv_range c ε x).2
  simpa only [one_mul] using scalar_mean_value convex_univ
    (fun x _ => (has_deriv c ε x).differentiableAt) (fun x _ => hd x)
    (mem_univ t) (mem_univ s)

end smoothPositivePart

/-- All estimates refer to the same smooth approximant, including both
endpoint conventions for its derivative. -/
theorem positive_part {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ (∀ s, 0 ≤ deriv (deriv ψ) s) ∧
      ∀ s, 0 ≤ ψ s ∧ ψ s ≤ max (s-c) 0 ∧ max (s-c) 0 - ψ s ≤ ε ∧
        (Ici (c+ε)).indicator (fun _ => (1:ℝ)) s ≤ deriv ψ s ∧
        deriv ψ s ≤ (Ioi c).indicator (fun _ => (1:ℝ)) s := by
  refine ⟨smoothPositivePart c ε, smoothPositivePart.smooth c ε,
    smoothPositivePart.zero_of_le he hc, smoothPositivePart.second_nonneg c he, fun s => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := smoothPositivePart.bounds he c s
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · by_cases h : s ∈ Ici (c+ε)
    · rw [indicator_of_mem h, smoothPositivePart.deriv_one he h]
    · rw [indicator_of_notMem h]
      exact (smoothPositivePart.deriv_range _ _ _).1
  · by_cases h : s ∈ Ioi c
    · rw [indicator_of_mem h]
      exact (smoothPositivePart.deriv_range _ _ _).2
    · rw [indicator_of_notMem h, smoothPositivePart.deriv_zero he (not_lt.mp h)]

end Curvature.Hilbert
