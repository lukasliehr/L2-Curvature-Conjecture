import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Simple functions and separable slice spaces

Lemmas 4.10–4.11. The simple functions have finite-measure fibres at
every nonzero value. Separability of the measure, which survives completion,
suffices for second countability of the square-integrable class space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace Curvature.Fourier

variable {X B : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup B]

/-- Lemma 4.10 (`st:xb-004:simple-finite-fibres`), with both an extended
and a real error bound for the same simple function. -/
theorem simple_finite_fibres {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p < ∞)
    {f : X → B} (hf : MemLp f p μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SimpleFunc X B, MemLp s p μ ∧ eLpNorm (f - ⇑s) p μ < ENNReal.ofReal ε ∧
      lpNorm (f - ⇑s) p μ < ε ∧ ∀ b : B, b ≠ 0 → μ (s ⁻¹' {b}) < ∞ := by
  obtain ⟨s, hs, hm⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp'.ne (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨s, hm, hs, ?_, s.measure_preimage_lt_top_of_memLp
    (zero_lt_one.trans_le hp).ne' hp'.ne hm⟩
  have ht := (ENNReal.toReal_lt_toReal ((hs.trans ENNReal.ofReal_lt_top).ne)
    ENNReal.ofReal_ne_top).mpr hs
  rwa [ENNReal.toReal_ofReal hε.le, toReal_eLpNorm (hf.1.sub hm.1)] at ht

theorem separable_square_classes [MeasurableSpace.CountablyGenerated X] (μ : Measure X)
    [SigmaFinite μ] (B : Type*) [NormedAddCommGroup B] [SeparableSpace B] :
    SeparableSpace (Lp B 2 μ) ∧ SeparableSpace (Lp B 2 μ.completion) := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  letI := isSeparable_of_sigmaFinite μ
  letI := instIsSeparableNullMeasurableSpaceCompletion μ
  exact ⟨inferInstance, inferInstance⟩

/-- Lemma 4.11 (`st:xb-004:separable-l2`) for Borel Euclidean volume. -/
theorem separable_euclidean_L2 (d : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))
    SeparableSpace (Lp 𝕜 2 μ) ∧ SeparableSpace (Lp 𝕜 2 μ.completion) :=
  separable_square_classes volume 𝕜

/-- This covers every Borel interval, including empty and singleton intervals. -/
theorem separable_interval_L2 (I : Set ℝ) (𝕜 : Type*) [RCLike 𝕜] :
    let μ := volume.restrict I
    SeparableSpace (Lp 𝕜 2 μ) ∧ SeparableSpace (Lp 𝕜 2 μ.completion) :=
  separable_square_classes (volume.restrict I) 𝕜

end Curvature.Fourier
