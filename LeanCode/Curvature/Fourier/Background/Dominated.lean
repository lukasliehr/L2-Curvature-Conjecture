import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Domination and the integrable endpoint

Lemmas 4.5–4.6 (`st:xb-004:dominated-integration` and
`st:xb-004:holder-endpoint`). There is no finiteness hypothesis on the
underlying measure, and the same bound works when the essential supremum
is zero.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Curvature.Fourier

variable {X B : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup B]

/-- All functions are integrable, and the integral of the norm difference tends to zero. -/
theorem dominated_integration {u : ℕ → X → B} {f : X → B} {g : X → ℝ}
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hg : Integrable g μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ g x) :
    (∀ n, Integrable (u n) μ) ∧ Integrable f μ ∧
      Tendsto (fun n => ∫ x, ‖u n x - f x‖ ∂μ) atTop (𝓝 0) := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop hu ht
  have hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x := by
    filter_upwards [ht, ae_all_iff.mpr hb] with x hx h
    exact le_of_tendsto hx.norm (.of_forall h)
  refine ⟨fun n => hg.mono' (hu n) (hb n), hg.mono' hm hle, ?_⟩
  let d := fun n x => ‖u n x - f x‖
  have hd (n) : AEStronglyMeasurable (d n) μ := ((hu n).sub hm).norm
  have hbd (n) : ∀ᵐ x ∂μ, ‖d n x‖ ≤ g x + g x := by
    filter_upwards [hb n, hle] with x hn hf
    rw [show d n x = _ from rfl, norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add hn hf)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => d n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ht] with x hx
    simpa [d] using (hx.sub (tendsto_const_nhds (x := f x))).norm
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence (fun x => g x + g x) hd (hg.add hg) hbd
      (f := fun _ => 0) hlim

/-- The nonnegative extended inequality, with finiteness of the product integral. -/
theorem holder_endpoint {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hi : (∫⁻ x, u x ∂μ) < ∞) (hb : essSup v μ < ∞) :
    AEMeasurable (fun x => u x * v x) μ ∧
    (∫⁻ x, u x * v x ∂μ) ≤ essSup v μ * (∫⁻ x, u x ∂μ) ∧
    (∫⁻ x, u x * v x ∂μ) < ∞ := by
  have h : (∫⁻ x, u x * v x ∂μ) ≤ essSup v μ * (∫⁻ x, u x ∂μ) := by
    rw [← lintegral_const_mul'' _ hu]
    refine lintegral_mono_ae ?_
    filter_upwards [ENNReal.ae_le_essSup v] with x hx
    rw [mul_comm (u x)]
    exact mul_le_mul_left hx _
  exact ⟨hu.mul hv, h, h.trans_lt (ENNReal.mul_lt_top hb hi)⟩

/-- Real integral and integrability of the product, for finite-valued inputs in particular. -/
theorem holder_endpoint_real {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hi : (∫⁻ x, u x ∂μ) < ∞) (hb : essSup v μ < ∞) :
    Integrable (fun x => (u x).toReal * (v x).toReal) μ ∧
    (∫ x, (u x).toReal * (v x).toReal ∂μ) ≤ (essSup v μ).toReal * ∫ x, (u x).toReal ∂μ := by
  obtain ⟨hm, h, hfin⟩ := holder_endpoint hu hv hi hb
  have hnorm := ENNReal.toReal_mono (ENNReal.mul_lt_top hb hi).ne h
  rw [ENNReal.toReal_mul, ← integral_toReal hm (ae_lt_top' hm hfin.ne),
    ← integral_toReal hu (ae_lt_top' hu hi.ne)] at hnorm
  simpa only [ENNReal.toReal_mul] using
    And.intro (integrable_toReal_of_lintegral_ne_top hm hfin.ne) hnorm

end Curvature.Fourier
