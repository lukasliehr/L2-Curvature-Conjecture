import Curvature.Sequence.Holder

/-!
# Interpolation of two finite seminorms

Lemma 75.2 (`st:xb-109:lp-interpolation`). Use the strongly
measurable representative of an almost everywhere strongly measurable
function. The reciprocal convention covers either infinite exponent.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Optical.Lapse

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
    {f : X → E} {p q r : ℝ≥0∞} {θ : ℝ}

theorem interpolation (hf : AEStronglyMeasurable f μ)
    (hp : eLpNorm f p μ < ⊤) (hq : eLpNorm f q μ < ⊤)
    (hθ : θ ∈ Ioo (0:ℝ) 1)
    (he : ENNReal.ofReal (1-θ) / p + ENNReal.ofReal θ / q = r⁻¹) :
    MemLp f r μ ∧ lpNorm f r μ ≤ lpNorm f p μ ^ (1-θ) * lpNorm f q μ ^ θ := by
  have H := Sequence.interpolation (μ := μ) (f := hf.mk f)
    (hf.stronglyMeasurable_mk.norm.measurable) (Ioo_subset_Icc_self hθ) he
  rw [← eLpNorm_congr_ae hf.ae_eq_mk,← eLpNorm_congr_ae hf.ae_eq_mk,
    ← eLpNorm_congr_ae hf.ae_eq_mk] at H
  have ht := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ.2.le) hp.ne)
    (ENNReal.rpow_lt_top_of_nonneg hθ.1.le hq.ne)
  refine ⟨⟨hf,H.trans_lt ht⟩,?_⟩
  simp only [← toReal_eLpNorm hf]
  exact (ENNReal.toReal_mono ht.ne H).trans_eq (by rw [ENNReal.toReal_mul,
    ENNReal.toReal_rpow,ENNReal.toReal_rpow])

end Curvature.Optical.Lapse
