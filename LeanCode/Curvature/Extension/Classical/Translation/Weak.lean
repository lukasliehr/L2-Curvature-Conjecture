import Curvature.Extension.Classical.Translation.Basic
import Curvature.Extension.Classical.Residual.Linear

/-!
# Translating the test action of weak derivatives

Only local integrability is used. This applies to every differentiated
component of the mixed Cartesian expressions on their actual domain.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped Distributions

noncomputable section

namespace Curvature.Extension.Classical

open Weighted Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X → E} (h : X)

theorem translated_integrable (hf : LocallyIntegrableOn f univ volume) :
    LocallyIntegrableOn (fun x => f (h + (1:ℝ) • x)) univ volume := by
  refine (locallyIntegrableOn_iff isOpen_univ.isLocallyClosed).mpr fun K _ hc => ?_
  exact (dilation_integral (μ := volume) h zero_lt_one K
    (hf.integrableOn_compact_subset (subset_univ _) (hc.image (by fun_prop)))).1


theorem translated_weak {vs : List X} (hd : HasWeakDeriv volume ⊤ vs f g) :
    HasWeakDeriv volume ⊤ vs (translate h f) (translate h g) := by
  suffices hh : HasWeakDeriv volume (dilated ⊤ h 1) vs (fun x => f (h + (1:ℝ) • x))
      (fun x => g (h + (1:ℝ) • x)) by
    simpa only [one_smul, translate, add_comm h, dilated_top] using! hh
  refine ⟨?_, ?_, fun φ => ?_⟩
  · rw [dilated_top]
    exact translated_integrable h hd.source
  · rw [dilated_top]
    exact translated_integrable h hd.target
  · let ψ := scaleTest h zero_lt_one φ
    have hl := dilation_integral_global h zero_lt_one (fun x => ψ x • g x)
    have hr := dilation_integral_global h zero_lt_one (fun x => testD vs ψ x • f x)
    have he (x : X) : testD vs φ x = testD vs ψ (h + (1:ℝ) • x) := by
      simpa only [one_pow, one_mul] using scaleTest_derivative h zero_lt_one φ vs x
    simp only [one_pow, inv_one, one_smul] at hl hr
    simp_rw [he, ← show ∀ y, ψ (h + (1:ℝ) • y) = φ y from scaleTest_apply h zero_lt_one φ]
    simpa only [one_smul, hl, hr] using hd.equation ψ

theorem weakD_translate {i : Spatial} {f g : X → ℝ} (hd : HasPartial i f)
    (he : g =ᵐ[volume] translate h f) :
    weakD i g =ᵐ[volume] translate h (weakD i f) :=
  Residual.on_volume (derivative_unique
    ((translated_weak h hd).congr (Residual.on_top he.symm) EventuallyEq.rfl))

end Curvature.Extension.Classical
