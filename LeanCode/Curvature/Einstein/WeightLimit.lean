import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Removing finite-norm multipliers

For `st:fd029-6:weight-limit`, lower semicontinuity of the Lebesgue
norm also works for multipliers that approach the limit from either
side. Measurability of the product follows by using the same sequence
of measurable representatives.
-/

open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Einstein

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞}
    {m : ℕ → X → ℝ} {w : X → ℝ} {A : X → E}

theorem weight_limit_enorm {H : ℝ≥0∞} (hH : H < ⊤)
    (ht : ∀ x, Tendsto (fun n => m n x) atTop (𝓝 (w x)))
    (hm : ∀ n, MemLp (m n • A) p μ)
    (hb : ∀ n, eLpNorm (m n • A) p μ ≤ H) :
    MemLp (w • A) p μ ∧ eLpNorm (w • A) p μ ≤ H := by
  have he : ∀ᵐ x ∂μ, Tendsto (fun n => (m n • A) x) atTop (𝓝 ((w • A) x)) :=
    .of_forall fun x => (ht x).smul tendsto_const_nhds
  have hc := Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hb)
    (fun n => (hm n).1) he
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).1) he,hc.trans_lt hH⟩,hc⟩

theorem weight_limit {H : ℝ} (hH : 0 ≤ H)
    (ht : ∀ x, Tendsto (fun n => m n x) atTop (𝓝 (w x)))
    (hm : ∀ n, MemLp (m n • A) p μ)
    (hb : ∀ n, lpNorm (m n • A) p μ ≤ H) :
    MemLp (w • A) p μ ∧ lpNorm (w • A) p μ ≤ H := by
  have hb' (n) : eLpNorm (m n • A) p μ ≤ ENNReal.ofReal H := by
    rw [ENNReal.le_ofReal_iff_toReal_le (hm n).2.ne hH,toReal_eLpNorm (hm n).1]
    exact hb n
  obtain ⟨h,hb''⟩ := weight_limit_enorm ENNReal.ofReal_lt_top ht hm hb'
  exact ⟨h,by rw [← toReal_eLpNorm h.1]; exact
    (ENNReal.le_ofReal_iff_toReal_le h.2.ne hH).mp hb''⟩

end Curvature.Einstein
