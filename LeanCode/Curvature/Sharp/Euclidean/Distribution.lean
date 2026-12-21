import Curvature.Sharp.Euclidean.Bands
import Curvature.Sobolev.RealOperators

/-!
# The spatial derivative of a real L² slice

The order-zero to order-minus-one map is defined before any
frequency localization. Its action on Schwartz tests is the
distributional derivative with the physical sign convention.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Real SchwartzMap LineDeriv
noncomputable section

namespace Curvature.Sharp.Euclidean

open Sobolev (L2Class Hs Complexified embedL2 axis)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem zero_frequency (u : L2Class 2 E) :
    ((Hs.realZeroEquiv 2 E).symm u).val.frequency =ᵐ[volume]
      (𝓕 (embedL2 u) : L2Class 2 (Complexified E)) := by
  let f := (Hs.realZeroEquiv 2 E).symm u
  have he : Hs.physical le_rfl f.val = embedL2 u := by
    rw [← Hs.embedL2_realPhysical]
    exact congrArg embedL2 ((Hs.realZeroEquiv 2 E).apply_symm_apply u)
  rw [← he]
  exact (Hs.fourier_physical le_rfl f.val).symm

def waveNumber (a : Fin 2) (ξ : X) : ℂ := 2 * π * Complex.I * ξ a

theorem single_symbol (a : Fin 2) (ξ : X) :
    Sobolev.multiSymbol (Pi.single a 1) ξ = waveNumber a ξ := by
  rw [← Sobolev.symbol_coordinates,List.perm_singleton.mp (Sobolev.single_coordinate_perm a).symm]
  simp [Sobolev.symbol,axis,EuclideanSpace.inner_single_right,waveNumber]

private theorem derivative_exists (a : Fin 2) :
    ∃ D : L2Class 2 E →L[ℝ] Hs.realSpace (-1) 2 E, ∀ u,
      ‖D u‖ ≤ ‖u‖ ∧
      (D u).val.frequency =ᵐ[volume] fun ξ => waveNumber a ξ •
        (𝓕 (embedL2 u) : L2Class 2 (Complexified E)) ξ := by
  let α : Sobolev.MultiIndex 2 := Pi.single a 1
  have ht : (0 : ℝ) - ((∑ j, α j : ℕ) : ℝ) = -1 := by simp [α]
  rw [← ht]
  refine ⟨Hs.derivativeOp 0 α ∘L
    (Hs.realZeroEquiv 2 E).symm.toContinuousLinearEquiv.toContinuousLinearMap,fun u => ⟨?_,?_⟩⟩
  · exact (Hs.derivativeOp_bound α ((Hs.realZeroEquiv 2 E).symm u)).trans_eq
      (LinearIsometryEquiv.norm_map _ u)
  · refine (Hs.frequency_partialClass α ((Hs.realZeroEquiv 2 E).symm u).val).trans ?_
    filter_upwards [zero_frequency u] with ξ hξ
    rw [Hs.derivativeFrequency, hξ, show Sobolev.multiSymbol α ξ = _ from single_symbol a ξ]

/-- Distributional spatial derivative of one real slice. -/
def derivative (a : Fin 2) : L2Class 2 E →L[ℝ] Hs.realSpace (-1) 2 E :=
  (derivative_exists a).choose

theorem derivative_bound (a : Fin 2) (u : L2Class 2 E) : ‖derivative a u‖ ≤ ‖u‖ :=
  ((derivative_exists a).choose_spec u).1

theorem derivative_fourier (a : Fin 2) (u : L2Class 2 E) :
    (derivative a u).val.frequency =ᵐ[volume]
      fun ξ => waveNumber a ξ • (𝓕 (embedL2 u) : L2Class 2 (Complexified E)) ξ :=
  ((derivative_exists a).choose_spec u).2

theorem derivative_action (a : Fin 2) (u : L2Class 2 E) (φ : 𝓢(X,ℂ)) :
    Hs.action (-1) (derivative a u).val φ =
      -(∫ x, (∂_{axis a} φ) x • embedL2 u x) := by
  let f := (Hs.realZeroEquiv 2 E).symm u
  have he : Hs.physical le_rfl f.val = embedL2 u := by
    rw [← Hs.embedL2_realPhysical]
    exact congrArg embedL2 ((Hs.realZeroEquiv 2 E).apply_symm_apply u)
  have hh := Hs.action_physical le_rfl f.val (∂_{axis a} φ)
  rw [he] at hh
  rw [← hh,Hs.action_of_representative _ (derivative_fourier a u),
    Hs.action_of_representative _ (zero_frequency u), ← integral_neg]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [axis,Sobolev.schwartz_derivative φ a (-ξ)]
  simp only [waveNumber,PiLp.neg_apply,Complex.real_smul,Complex.ofReal_neg,smul_eq_mul,
    ← mul_smul,← neg_smul]
  congr 1
  ring

end Curvature.Sharp.Euclidean
