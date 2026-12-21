import Curvature.Analysis.Sequence
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Triangle inequality for extended square sums

Part 19, Lemma 130.2 (`st:xb-195:square-sum`). Use the extended
Minkowski inequality directly on counting measure. This includes
infinite entries and empty index sets.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Sequence

variable {ι : Type*} [Countable ι]

theorem square_sum {a b c : ι → ℝ≥0∞} (h : ∀ i, c i ≤ a i + b i) :
    ellTwo c ≤ ellTwo a + ellTwo b := by
  letI : MeasurableSpace ι := ⊤
  letI : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  have ht := ENNReal.lintegral_Lp_add_le (μ := Measure.count)
    (measurable_of_countable a).aemeasurable (measurable_of_countable b).aemeasurable
    (by norm_num : (1:ℝ) ≤ 2)
  refine le_trans (b := ellTwo (a + b)) ?_ ?_
  · exact ENNReal.rpow_le_rpow
      (ENNReal.tsum_le_tsum (fun i => pow_le_pow_left₀ zero_le (h i) 2)) (by norm_num)
  · simpa [ellTwo,lintegral_count] using ht

theorem familyNorm_add {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] (a b : ∀ i, E i) :
    familyNorm (a + b) ≤ familyNorm a + familyNorm b :=
  square_sum fun i => enorm_add_le (a i) (b i)

end Curvature.Sequence
