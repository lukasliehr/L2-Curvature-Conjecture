import Curvature.Bel.Cutoff.Measure

/-!
# Integration on fixed optical faces

Remark 73.8 (`st:fm098-2:integration`). The nonnegative integrals are
extended, and the Bochner limit and both orders of integration use the
same representatives throughout.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Curvature.Optical.Integration

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

theorem fatou {u : ℕ → X → ℝ≥0∞} {f : X → ℝ≥0∞} (hm : ∀ j, Measurable (u j))
    (ht : ∀ x, Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    (∫⁻ x, f x ∂μ) ≤ liminf (fun j => ∫⁻ x, u j x ∂μ) atTop :=
  (lintegral_congr fun x => (ht x).liminf_eq.symm).trans_le (Bel.Cutoff.fatou μ hm)

theorem integral_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : X → E} (hf : Integrable f μ) :
    (∫ x, L (f x) ∂μ) = L (∫ x, f x ∂μ) :=
  L.integral_comp_comm hf

theorem dominated {u : ℕ → X → ℝ} {w f : X → ℝ}
    (hm : ∀ j, AEStronglyMeasurable (u j) μ) (hw : Integrable w μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, |u j x| ≤ w x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => ∫ x, u j x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  Bel.Cutoff.dominated_sequence hw hm (by simpa only [Real.norm_eq_abs] using hb) ht

theorem tonelli [SFinite μ] [SFinite ν] {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν :=
  Bel.Cutoff.tonelli hf.aemeasurable

end Curvature.Optical.Integration
