import Curvature.Measure.Holder

/-!
# Hölder for a length bounded by a product

Part 14, `st:xb-145:holder-lengths`. The dominated product estimate is applied to
three real functions with numerical factor one. Only the scalar lengths enter, so
the normed fibres that produce them may vary from point to point.
-/

open MeasureTheory
open scoped ENNReal

namespace Curvature.Optical.Section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q r : ℝ≥0∞}

/-- Hölder for nonnegative a.e. strongly measurable functions with `w ≤ a * b` almost
everywhere. The upper bound is finite and `w` belongs to the target space. -/
theorem holder_lengths (_hp : 1 ≤ p) (_hq : 1 ≤ q) (_hr : 1 ≤ r) (he : r⁻¹ = p⁻¹ + q⁻¹)
    {a b w : X → ℝ} (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x) (hw₀ : ∀ x, 0 ≤ w x)
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hw : AEStronglyMeasurable w μ) (hle : ∀ᵐ x ∂μ, w x ≤ a x * b x)
    (hap : eLpNorm a p μ < ∞) (hbq : eLpNorm b q μ < ∞) :
    eLpNorm w r μ ≤ eLpNorm a p μ * eLpNorm b q μ ∧
      eLpNorm a p μ * eLpNorm b q μ < ∞ ∧ MemLp w r μ := by
  obtain ⟨hm, hn, ht, -⟩ := holder_of_ae_le_mul he.symm ⟨ha, hap⟩ ⟨hb, hbq⟩ hw zero_le_one
    (hle.mono fun x hx => by
      simpa only [one_mul, Real.norm_of_nonneg (ha₀ x), Real.norm_of_nonneg (hb₀ x),
        Real.norm_of_nonneg (hw₀ x)] using hx)
  simp only [ENNReal.ofReal_one, one_mul] at hn ht
  exact ⟨hn, ht, hm⟩

/-- The same estimate for the lengths of three sections of families of normed fibres.
No topology on the total spaces is used. -/
theorem holder_section_lengths {E F G : X → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedAddCommGroup (G x)]
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (he : r⁻¹ = p⁻¹ + q⁻¹)
    {u : ∀ x, E x} {v : ∀ x, F x} {z : ∀ x, G x}
    (hu : AEStronglyMeasurable (fun x => ‖u x‖) μ)
    (hv : AEStronglyMeasurable (fun x => ‖v x‖) μ)
    (hz : AEStronglyMeasurable (fun x => ‖z x‖) μ) (hle : ∀ᵐ x ∂μ, ‖z x‖ ≤ ‖u x‖ * ‖v x‖)
    (hup : eLpNorm (fun x => ‖u x‖) p μ < ∞) (hvq : eLpNorm (fun x => ‖v x‖) q μ < ∞) :
    eLpNorm (fun x => ‖z x‖) r μ ≤ eLpNorm (fun x => ‖u x‖) p μ * eLpNorm (fun x => ‖v x‖) q μ ∧
      eLpNorm (fun x => ‖u x‖) p μ * eLpNorm (fun x => ‖v x‖) q μ < ∞ ∧
        MemLp (fun x => ‖z x‖) r μ :=
  holder_lengths hp hq hr he (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hu hv hz hle hup hvq

end Curvature.Optical.Section
