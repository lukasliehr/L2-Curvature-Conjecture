import Curvature.Bel.Cutoff.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Signed integration against a chart density

For `st:fg021-1:signed-density`, the a.e. version permits total
chart representatives on a restricted parameter measure. The
density is real and nonnegative. It may vanish.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Bel.Cuts

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A}
    {Y : A → B} {w : A → ℝ} {f : B → ℝ}

theorem signed_density_ae (hy : AEMeasurable Y μ) (hw : AEMeasurable w μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hf : Integrable f ((μ.withDensity fun x => ENNReal.ofReal (w x)).map Y)) :
    Integrable (fun x => w x * f (Y x)) μ ∧
      (∫ y, f y ∂(μ.withDensity fun x => ENNReal.ofReal (w x)).map Y) =
        ∫ x, w x * f (Y x) ∂μ := by
  let ρ := fun x => ENNReal.ofReal (w x)
  have he : AEMeasurable ρ μ := hw.ennreal_ofReal
  have hi : ∀ᵐ x ∂μ, ρ x < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hm := hy.mono_ac (withDensity_absolutelyContinuous μ ρ)
  have hc : (fun x => (ρ x).toReal • f (Y x)) =ᵐ[μ] (fun x => w x * f (Y x)) := by
    filter_upwards [hp] with x hx
    rw [show (ρ x).toReal = w x from ENNReal.toReal_ofReal hx,smul_eq_mul]
  exact ⟨((integrable_withDensity_iff_integrable_smul₀' he hi).mp
    (hf.comp_aemeasurable hm)).congr hc,
    (integral_map hm hf.1).trans
      ((integral_withDensity_eq_integral_toReal_smul₀ he hi (f ∘ Y)).trans
        (integral_congr_ae hc))⟩

theorem signed_density (hy : Measurable Y) (hw : Measurable w) (hp : ∀ x, 0 ≤ w x)
    (hf : Integrable f ((μ.withDensity fun x => ENNReal.ofReal (w x)).map Y)) :
    Integrable (fun x => w x * f (Y x)) μ ∧
      (∫ y, f y ∂(μ.withDensity fun x => ENNReal.ofReal (w x)).map Y) =
        ∫ x, w x * f (Y x) ∂μ :=
  signed_density_ae hy.aemeasurable hw.aemeasurable (.of_forall hp) hf

end Curvature.Bel.Cuts
