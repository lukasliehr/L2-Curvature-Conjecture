import Curvature.Analysis.FiniteHolder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Hölder on a finite-measure set

Lemma 77.3 (`st:xb-112:finite-measure-holder`). Use the extended
inequality for the restricted measure before converting the product
to a real number. The positive exponent includes the null-set case.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Optical

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {A : Set X} {r q : ℝ}

theorem finite_measure_holder (hA : MeasurableSet A) (hf : μ A < ⊤)
    (hr : 1 ≤ r) (hrq : r < q) (u : Lp E (ENNReal.ofReal q) μ) :
    ∃ hm : MemLp (A.indicator ⇑u) (ENNReal.ofReal r) μ,
      ‖hm.toLp _‖ ≤ (μ A).toReal ^ (1 / r - 1 / q) * ‖u‖ := by
  have hr₀ := zero_lt_one.trans_le hr
  have hq₀ := hr₀.trans hrq
  have he : 0 ≤ 1 / r - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hr₀ hrq.le)
  have h : eLpNorm (A.indicator ⇑u) (ENNReal.ofReal r) μ ≤
      μ A ^ (1 / r - 1 / q) * eLpNorm u (ENNReal.ofReal q) μ := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hA]
    have h' := eLpNorm_restrict_le_of_le (U := A) (ENNReal.ofReal_le_ofReal hrq.le)
      (Lp.memLp u).1.restrict
    rw [ENNReal.toReal_ofReal hr₀.le, ENNReal.toReal_ofReal hq₀.le] at h'
    exact h'.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  have ht := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg he hf.ne) (Lp.eLpNorm_ne_top u)
  refine ⟨⟨(Lp.memLp u).1.indicator hA, h.trans_lt (lt_top_iff_ne_top.mpr ht)⟩, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def u]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow] using ENNReal.toReal_mono ht h

end Curvature.Optical
