import Curvature.Atoms.Background

/-!
# Weighted slicing along one normal line

Lemma 109.6 (`st:fm161-2:slicing`). Integrate on the open interval
before changing variables. Both endpoint pairs are null, also for
a singleton. The upper bound uses the measure of the actual image,
with no lower bound on the derivative.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Atoms

variable {s : ℝ} {u d : ℝ → ℝ} (hs : 0 ≤ s)
    (hu : ContinuousOn u (Icc 0 s))
    (hd : ∀ t ∈ Ioo 0 s, HasDerivAt u (d t) t)
    (hsgn : (∀ t ∈ Ioo 0 s, 0 < d t) ∨ ∀ t ∈ Ioo 0 s, d t < 0)

include hs hu hd hsgn

theorem slicing (p : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc (0:ℝ) s, ENNReal.ofReal |d t| * p (u t)) =
      (∫⁻ v in u '' (Icc 0 s), p v) ∧
    (∫⁻ v in u '' (Icc 0 s), p v) ≤ ∫⁻ v, p v := by
  obtain ⟨hi,hb⟩ := IntervalSubstitution.bijection hs hu hd hsgn
  have he : u '' Icc 0 s = uIcc (u 0) (u s) := by
    rcases IntervalSubstitution.monotone hu hd hsgn with h|h
    · have h' := h.monotoneOn
      rw [hu.image_Icc_of_monotoneOn hs h',uIcc_of_le
        (h' (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs)]
    · have h' := h.antitoneOn
      rw [hu.image_Icc_of_antitoneOn hs h',uIcc_of_ge
        (h' (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs)]
  refine ⟨?_,setLIntegral_le_lintegral _ _⟩
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := u) (f' := d) measurableSet_Ioo
    (fun t ht => (hd t ht).hasDerivWithinAt) (hi.mono Ioo_subset_Icc_self) p
  rw [hb.image_eq] at h
  rw [← restrict_Ioo_eq_restrict_Icc,← h,he]
  exact congrArg (fun m => ∫⁻ v, p v ∂m) restrict_Ioo_eq_restrict_Icc

variable {D : ℝ} (hD : 0 ≤ D) (hb : ∀ t ∈ Ioo 0 s, |d t| ≤ D)

include hD hb

theorem image_length :
    volume (u '' Icc 0 s) ≤ ENNReal.ofReal (D * s) := by
  have h := (slicing hs hu hd hsgn (fun _ => 1)).1
  simp only [mul_one,setLIntegral_const,one_mul] at h
  rw [← h,← restrict_Ioo_eq_restrict_Icc]
  calc
    _ ≤ ∫⁻ _ in Ioo (0:ℝ) s, ENNReal.ofReal D :=
      setLIntegral_mono' measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal (hb t ht)
    _ = _ := by rw [setLIntegral_const,Real.volume_Ioo,sub_zero,ENNReal.ofReal_mul hD]

/-- Extended-integral form of the weighted line estimate. -/
theorem slicing_l2 {h : ℝ → ℂ} (hh : MemLp h 2 volume) :
    (∫⁻ t in Icc (0:ℝ) s, ENNReal.ofReal |d t| * ‖h (u t)‖ₑ) ≤
      ENNReal.ofReal (√(D * s) * lpNorm h 2 volume) := by
  rw [(slicing hs hu hd hsgn (fun v => ‖h v‖ₑ)).1,← eLpNorm_one_eq_lintegral_enorm,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),ofReal_lpNorm hh]
  refine (eLpNorm_restrict_le_of_le (by norm_num : (1:ℝ≥0∞) ≤ 2) hh.1.restrict).trans
    (mul_le_mul' ?_ (eLpNorm_mono_measure _ Measure.restrict_le_self))
  have he : 1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal = (1/2:ℝ) := by norm_num
  rw [he,Real.sqrt_eq_rpow,← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD hs) (by norm_num)]
  exact ENNReal.rpow_le_rpow (image_length hs hu hd hsgn hD hb) (by norm_num)

end Curvature.Atoms
