import Curvature.Sharp.Background.Calculus
import Curvature.Sharp.Background.Density
import Curvature.Sharp.Background.Measures
import Curvature.Sharp.Background.Polar
import Curvature.Sharp.Background.Scaling

/-!
# Background results for the sharp estimates

Remark 23.3 (`st:sharp-a:background`). The measure lemmas also use
`Fourier.tonelli`, `Fourier.holder_integral`, `Fourier.bochner_rules`
and `Sobolev.extendedRepresentative`. Fourier conventions are those of
`Sobolev.plancherel_extension`, `Sobolev.schwartz_integrals` and
`Sobolev.weak_coordinate_fourier`, with the domain of the latter given by
`Sobolev.exists_weak_coordinate_iff`. Real restrictions and the action
on finite lists use the complexification and the coordinate identities
in `Curvature.Sharp.PlaneAction`.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

namespace Background

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem right_integral {B : Type*} [MeasurableSpace B] {ν : Measure B} [SFinite ν]
    {f : A × B → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ :=
  lintegral_prod _ hf

theorem finite_product {u v : A → ℝ≥0∞} {p q r : ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) (he : p⁻¹ + q⁻¹ = r⁻¹)
    (hp : eLpNorm u p μ < ⊤) (hq : eLpNorm v q μ < ⊤) :
    eLpNorm (u*v) r μ < ⊤ ∧ (eLpNorm (u*v) r μ).toReal ≤
      (eLpNorm u p μ).toReal * (eLpNorm v q μ).toReal := by
  have hh := extended_norm_product hu hv he
  have hf := ENNReal.mul_lt_top hp hq
  exact ⟨hh.trans_lt hf, by simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono hf.ne hh⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem norm_integral [NormedSpace ℝ E] (f : A → E) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, ‖f x‖ ∂μ :=
  norm_integral_le_integral_norm _

theorem complex_maps [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    {f : A → E} (hf : Integrable f μ) (L : E →L[ℂ] F) (K : E →L⋆[ℂ] F) :
    (∫ x, L (f x) ∂μ) = L (∫ x, f x ∂μ) ∧ (∫ x, K (f x) ∂μ) = K (∫ x, f x ∂μ) :=
  ⟨L.integral_comp_comm hf, K.integral_comp_commSL RCLike.conj_smul hf⟩

theorem pair_integrable [InnerProductSpace ℂ E] [CompleteSpace E]
    (u : L2Class 2 E) (φ : 𝓢(X,ℂ)) :
    Integrable (fun x => φ x • u x) ∧
      Integrable (fun ξ => 𝓕 φ (-ξ) • (𝓕 u : L2Class 2 E) ξ) := by
  refine ⟨memLp_one_iff_integrable.mp ((Lp.memLp u).smul (φ.memLp 2)),?_⟩
  let f := (Hs.zeroEquiv 2 E).symm u
  have hh := Hs.fourier_physical le_rfl f
  rw [Hs.physical_zero,show Hs.zeroEquiv 2 E f = u from (Hs.zeroEquiv 2 E).apply_symm_apply _] at hh
  refine (Hs.integrable_action f φ).congr ?_
  filter_upwards [hh] with ξ h
  exact congrArg (𝓕 φ (-ξ) • ·) h.symm

end Background
end Curvature.Sharp
