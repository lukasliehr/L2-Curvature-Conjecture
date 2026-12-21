import Curvature.Parabolic.Fourier
import Curvature.Parabolic.Sobolev.Integer

/-!
# Distributional derivatives at all orders

Lemma `st:parabolic:sobolev`. The absolute bilinear pairing
tests the negative-order derivative as well as the classical
one. The inverse Fourier transform on the test contributes
the integration-by-parts sign.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]
open Sobolev (multiSymbol schwartzD)

theorem signed_test (α : MultiIndex d) (φ : 𝓢(Domain d,ℂ)) (ξ : Domain d) :
    ((-1:ℝ)^(∑ i, α i)) • 𝓕 (schwartzD (coordinateDirections α) φ) (-ξ) =
      multiSymbol α ξ * 𝓕 φ (-ξ) := by
  have hh := Sobolev.signed_fourierInv_schwartzD (coordinateDirections α) φ ξ
  rw [SchwartzMap.fourierInv_coe,SchwartzMap.fourierInv_coe,
    Real.fourierInv_eq_fourier_neg,Real.fourierInv_eq_fourier_neg,
    Sobolev.coordinateDirections_length,Sobolev.symbol_coordinates] at hh
  exact hh

theorem partial_action [InnerProductSpace ℂ E] [CompleteSpace E] (s : ℝ) (α : MultiIndex d)
    (f : Hs (s + ((∑ i, α i : ℕ):ℝ)) d E) (φ : 𝓢(Domain d,ℂ)) :
    Hs.action s (partialDeriv s α E f) φ =
      ((-1:ℝ) ^ (∑ i, α i)) • Hs.action _ f (schwartzD (coordinateDirections α) φ) := by
  rw [Hs.action_integral,Hs.action_integral,← integral_smul]
  apply integral_congr_ae
  filter_upwards [partialDeriv_frequency s α f] with ξ hξ
  rw [hξ,Hs.derivativeFrequency,← mul_smul,mul_comm,← signed_test,smul_assoc]

end Curvature.Parabolic
