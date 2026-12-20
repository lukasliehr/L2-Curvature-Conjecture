import Curvature.Harmonic.DifferenceFourier.Forward
import Curvature.Harmonic.Localization.Regular

/-!
# Translation and the ordered Hessian norm

The integer-order norm in `sc:harmonic:ricci-flat-smooth` is exactly
translation invariant. In the order-two formula the Hessian is summed
over all ordered pairs, including both orders of each mixed pair.
-/

open Filter MeasureTheory
noncomputable section

namespace Curvature.RicciCoordinates.Difference
open Sobolev

variable {n : ℕ} {f : Scalar} {F : Fin 3 → Scalar} {H : Fin 3 → Fin 3 → Scalar}

/-- Arbitrary translations preserve the Fourier norm at every integer order. -/
theorem Regular.translate (hf : Regular n f) (a : X 3) :
    ∃ hg : Regular n (fun x => f (x + a)), hg.fourierNorm = hf.fourierNorm := by
  let hg := hf.mem.comp_measurePreserving (measurePreserving_add_right volume a)
  have he : ∀ᵐ ξ ∂volume,
      ‖weightedTransform n (embedL2 (hg.toLp _)) ξ‖ =
        ‖weightedTransform n (embedL2 (hf.mem.toLp _)) ξ‖ := by
    filter_upwards [scalarFourier_translate hf.mem a] with ξ hξ
    change ‖weight ξ ^ n • scalarFourier hg ξ‖ = ‖weight ξ ^ n • scalarFourier hf.mem ξ‖
    rw [hξ, norm_smul, norm_smul (weight ξ ^ n), norm_smul, norm_kernel, one_mul]
  have hc : Continuous (fun ξ : X 3 => weight ξ ^ n) := continuous_weight.pow _
  have hm := hf.weighted.of_le (hc.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable (scalarFourier hg))) (he.mono fun _ h => h.le)
  let hg' : Regular n (fun x => f (x + a)) := ⟨hg,(real_hasL2Partials_iff _ _).mpr hm⟩
  refine ⟨hg', ?_⟩
  rw [fourierNorm, fourierNorm, Lp.norm_toLp, Lp.norm_toLp]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae he)

private theorem weight_four (ξ : X 3) (z : Complexified ℝ) :
    ‖weight ξ ^ 2 • z‖ ^ 2 = ‖z‖ ^ 2 + 2 * ∑ a, ‖derivSymbol a ξ • z‖ ^ 2 +
      ∑ a, ∑ b, ‖derivSymbol a ξ • derivSymbol b ξ • z‖ ^ 2 := by
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_pow, weight_sq_coordinates]
  simp only [norm_smul, mul_pow, norm_derivSymbol, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The order-two norm with the given representatives of the weak derivatives. -/
theorem Jet₂.fourierNorm_sq (w : Jet₂ f F H) :
    w.regular.fourierNorm ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 +
      2 * ∑ a, (eLpNorm (F a) 2 volume).toReal ^ 2 +
      ∑ a, ∑ b, (eLpNorm (H a b) 2 volume).toReal ^ 2 := by
  have hw₁ (a) := scalarFourier_deriv a w.mem (w.first a) (w.weak₁ a)
  have hw₂ (a b) := scalarFourier_deriv a (w.first b) (w.second a b) (w.weak₂ a b)
  have he : ∀ᵐ ξ ∂volume,
      ‖w.regular.weighted.toLp _ ξ‖ ^ 2 = ‖scalarFourier w.mem ξ‖ ^ 2 +
        2 * ∑ a, ‖scalarFourier (w.first a) ξ‖ ^ 2 +
        ∑ a, ∑ b, ‖scalarFourier (w.second a b) ξ‖ ^ 2 := by
    filter_upwards [w.regular.weighted.coeFn_toLp, ae_all_iff.mpr hw₁,
      ae_all_iff.mpr fun a => ae_all_iff.mpr (hw₂ a)] with ξ hξ h₁ h₂
    rw [hξ]
    simp only [h₂, h₁]
    exact weight_four ξ (scalarFourier w.mem ξ)
  have hi₁ (a) (_ : a ∈ Finset.univ) := l2_sq_integrable (scalarFourier (w.first a))
  have hi₂ (a b) (_ : b ∈ Finset.univ) := l2_sq_integrable (scalarFourier (w.second a b))
  have hi₃ (a) (_ : a ∈ Finset.univ) := integrable_finsetSum _ (hi₂ a)
  rw [Regular.fourierNorm, l2_norm_sq, integral_congr_ae he]
  have hi : Integrable (fun ξ => ‖scalarFourier w.mem ξ‖ ^ 2 +
      2 * ∑ a, ‖scalarFourier (w.first a) ξ‖ ^ 2) volume :=
    (l2_sq_integrable _).add ((integrable_finsetSum _ hi₁).const_mul _)
  rw [integral_add hi (integrable_finsetSum _ hi₃),
    integral_add (l2_sq_integrable _) ((integrable_finsetSum _ hi₁).const_mul _), integral_const_mul,
    integral_finsetSum _ hi₁, integral_finsetSum _ hi₃]
  simp_rw [integral_finsetSum _ (hi₂ _), ← l2_norm_sq, norm_scalarFourier]

end Curvature.RicciCoordinates.Difference
