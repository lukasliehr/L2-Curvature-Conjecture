import Curvature.Fourier.ProductL2.Isometry
import Curvature.Measure.CompletedProducts
import Curvature.Measure.Mollifier

/-!
# Product L² under completion

Part 1, `st:fourier:product-L2`, Step 6. Keep the completion of the
product separate from the product of the completions. Their L² classes
are isometrically identified through functions equal almost everywhere.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Fourier.ProductL2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (μ : Measure X) (ν : Measure Y)

def completion : Lp E 2 μ ≃ₗᵢ[𝕜] Lp E 2 μ.completion := by
  apply LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ (α := NullMeasurableSpace X μ) (β := X)
      𝕜 id (measurePreserving_from_completion μ))
  intro u
  have hm := (memLp_completion_iff (μ := μ)).mp (Lp.memLp u)
  refine ⟨hm.toLp _, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_from_completion μ)).trans
    hm.coeFn_toLp

theorem completion_apply (u : Lp E 2 μ) : ⇑(completion 𝕜 μ u) =ᵐ[μ] u :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_from_completion μ)

variable [SigmaFinite μ] [SigmaFinite ν]

def completeProduct :
    Lp E 2 (μ.prod ν).completion ≃ₗᵢ[𝕜] Lp E 2 (μ.completion.prod ν.completion) := by
  haveI := (measurePreserving_from_completion μ).sigmaFinite
  haveI := (measurePreserving_from_completion ν).sigmaFinite
  apply LinearIsometryEquiv.symm
  apply LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ (α := NullMeasurableSpace (X × Y) (μ.prod ν))
      (β := NullMeasurableSpace X μ × NullMeasurableSpace Y ν)
      𝕜 id (measurePreserving_completed_product μ ν))
  intro u
  let v := (completion 𝕜 (μ.prod ν)).symm u
  have hp := (measurePreserving_from_completion μ).prod (measurePreserving_from_completion ν)
  let w := Lp.compMeasurePreserving _ hp v
  refine ⟨w, Lp.ext ?_⟩
  have hw := Lp.coeFn_compMeasurePreserving w (measurePreserving_completed_product μ ν)
  have he := (measurePreserving_completed_product μ ν).quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving v hp)
  have hv : ⇑v =ᵐ[μ.prod ν] u := by
    have H := (completion_apply 𝕜 (μ.prod ν) v).symm
    rw [show completion 𝕜 (μ.prod ν) v = u from LinearIsometryEquiv.apply_symm_apply _ _] at H
    exact H
  exact hw.trans (he.trans hv)

theorem completeProduct_apply (u : Lp E 2 (μ.prod ν).completion) :
    ⇑(completeProduct 𝕜 μ ν u) =ᵐ[μ.prod ν] u := by
  let w := completeProduct 𝕜 μ ν u
  have hw : ⇑((completeProduct 𝕜 μ ν).symm w) =ᵐ[μ.prod ν] w :=
    Lp.coeFn_compMeasurePreserving w (measurePreserving_completed_product μ ν)
  rw [show (completeProduct 𝕜 μ ν).symm w = u from LinearIsometryEquiv.symm_apply_apply _ _] at hw
  exact hw.symm

variable [SeparableSpace E] [CompleteSpace E] [SeparableSpace (Lp ℝ 2 ν)]

def completedEquiv :
    Lp E 2 (μ.prod ν).completion ≃ₗᵢ[𝕜] Lp (Lp E 2 ν.completion) 2 μ.completion := by
  letI := (measurePreserving_from_completion ν).sigmaFinite
  letI := measure_separable ν
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact (completeProduct 𝕜 μ ν).trans (equiv 𝕜 μ.completion ν.completion)

theorem completed_represents (u : Lp E 2 (μ.prod ν).completion) :
    ∀ᵐ x ∂μ, (fun y => u (x,y)) =ᵐ[ν] completedEquiv 𝕜 μ ν u x := by
  letI := (measurePreserving_from_completion ν).sigmaFinite
  letI := measure_separable ν
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have h := represents (μ := μ.completion) (ν := ν.completion) (completeProduct 𝕜 μ ν u)
  rw [μ.ae_completion] at h
  filter_upwards [h,Measure.ae_ae_eq_curry_of_prod (completeProduct_apply 𝕜 μ ν u)] with x he hx
  exact hx.symm.trans he

end Curvature.Fourier.ProductL2
