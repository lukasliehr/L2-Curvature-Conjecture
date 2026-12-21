import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Measurable restrictions and indicator masks

Lemma `st:xb-195:measurable-restriction`. The indicator acts on
classes for a fixed restricted measure. In particular the ambient
space of the operator does not change when choosing a smaller cut.
-/

open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Regional

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X} {D F : Set X}

theorem restrict_integral (hD : MeasurableSet D) (hs : D ⊆ F) (q : X → ℝ≥0∞) :
    (∫⁻ x in D, q x ∂μ) = ∫⁻ x in F, D.indicator q x ∂μ ∧
      (∫⁻ x in F, D.indicator q x ∂μ) ≤ ∫⁻ x in F, q x ∂μ := by
  constructor
  · rw [lintegral_indicator hD,Measure.restrict_restrict_of_subset hs]
  · exact lintegral_mono (indicator_le_self' (fun _ _ => zero_le))

variable [NormedAddCommGroup V]

theorem restrict_norm (hs : D ⊆ F) (f : X → V) (p : ℝ≥0∞) :
    eLpNorm f p (μ.restrict D) ≤ eLpNorm f p (μ.restrict F) :=
  eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hs)

theorem restrict_complete [CompleteSpace V] : CompleteSpace (Lp V 2 (μ.restrict F)) :=
  inferInstance

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]

private theorem mask_mem (μ : Measure X) (hD : MeasurableSet D) :
    MemLp (D.indicator (fun _ => (1:𝕜))) ⊤ μ := by
  apply memLp_top_of_bound (aestronglyMeasurable_const.indicator hD) 1
  exact .of_forall fun x => by by_cases h : x ∈ D <;> simp [h]

def mask (V : Type*) [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (μ : Measure X) (hD : MeasurableSet D) : Lp V 2 μ →L[𝕜] Lp V 2 μ :=
  (ContinuousLinearMap.lsmul 𝕜 (E := V) 𝕜).holderL μ ⊤ 2 2 ((mask_mem 𝕜 μ hD).toLp _)

theorem mask_ae (hD : MeasurableSet D) (f : Lp V 2 μ) :
    ⇑(mask 𝕜 V μ hD f) =ᵐ[μ] D.indicator f := by
  have hh := mask_mem 𝕜 μ hD
  refine ((ContinuousLinearMap.lsmul 𝕜 (E := V) 𝕜).coeFn_holder
    (r := 2) (hh.toLp _) f).trans ?_
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx,ContinuousLinearMap.lsmul_apply]
  by_cases h : x ∈ D <;> simp [h]

theorem mask_norm (μ : Measure X) (hD : MeasurableSet D) : ‖mask 𝕜 V μ hD‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mask_ae 𝕜 hD f] with x hx
  rw [hx,one_mul]
  by_cases h : x ∈ D <;> simp [h]

end Curvature.Regional
