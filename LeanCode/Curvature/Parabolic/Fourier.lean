import Curvature.Parabolic.Fourier.Operators
import Curvature.Parabolic.Fourier.Partial
import Curvature.Parabolic.Fourier.Components
import Curvature.Sobolev.IntegralPlancherel

/-!
# Parabolic Fourier conventions

Definition `st:parabolic:fourier`. The plane and higher dimensions
use the original Hilbert completion with its negative-sign transform.
The isometry in these conventions multiplies by λ^(s/2).
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]
open Sobolev (HasWeakPartial multiSymbol)

theorem power_lambda (s : ℝ) (ξ : Domain d) : lambda ξ ^ (s / 2) = weight ξ ^ s := by
  rw [lambda_eq,← Real.rpow_two,← Real.rpow_mul (Sobolev.weight_pos ξ).le,
    show (2:ℝ)*(s/2) = s by ring]

variable [InnerProductSpace ℂ E]

theorem weighted_isometry (s : ℝ) (f : Hs s d E) (ξ : Domain d) :
    Hs.store s d E f ξ = lambda ξ ^ (s/2) • f.frequency ξ := by
  rw [power_lambda,Hs.recover]
  rfl

theorem weighted_inverse (s : ℝ) (f : L2Class d E) (ξ : Domain d) :
    ((Hs.store s d E).symm f).frequency ξ = lambda ξ ^ (-s/2) • f ξ := by
  rw [power_lambda]
  rfl

theorem norm_sq_parabolic (s : ℝ) (f : Hs s d E) :
    ‖f‖ ^ 2 = ∫ ξ, lambda ξ ^ s * ‖f.frequency ξ‖ ^ 2 := by
  rw [Hs.norm_sq_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun ξ => by
    dsimp only
    rw [lambda_eq,Real.rpow_mul (Sobolev.weight_pos ξ).le,Real.rpow_two])

theorem partial_multiplier_le (α : MultiIndex d) (ξ : Domain d) :
    ‖multiSymbol α ξ‖^2 ≤ lambda ξ ^ (∑ i, α i) := by
  rw [lambda_eq,pow_right_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (Sobolev.norm_multiSymbol_le
    (Sobolev.mem_indices.mpr le_rfl) ξ) 2

def partialDeriv (s : ℝ) (α : MultiIndex d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    Hs (s + ((∑ i, α i : ℕ):ℝ)) d E →L[ℂ] Hs s d E :=
  Hs.lower (by rw [add_sub_cancel_right] : s ≤ s + ((∑ i, α i : ℕ):ℝ) - ((∑ i, α i : ℕ):ℝ)) ∘L
    (show Hs (s + ((∑ i, α i : ℕ):ℝ)) d E →L[ℂ]
        Hs (s + ((∑ i, α i : ℕ):ℝ) - ((∑ i, α i : ℕ):ℝ)) d E from
      LinearMap.mkContinuous
        { toFun := Hs.partialClass α
          map_add' := by
            intro f g
            apply Hs.frequency_ext
            refine (Hs.frequency_partialClass α _).trans (EventuallyEq.trans ?_
              (Hs.frequency_add (Hs.partialClass α f) (Hs.partialClass α g)).symm)
            filter_upwards [Hs.frequency_partialClass α f,Hs.frequency_partialClass α g,
              Hs.frequency_add f g] with ξ hf hg hu
            rw [Pi.add_apply,hf,hg,Hs.derivativeFrequency,hu,Pi.add_apply,smul_add]
            rfl
          map_smul' := by
            intro c f
            apply Hs.frequency_ext
            refine (Hs.frequency_partialClass α _).trans (EventuallyEq.trans ?_
              (Hs.frequency_smul c (Hs.partialClass α f)).symm)
            filter_upwards [Hs.frequency_partialClass α f,Hs.frequency_smul c f] with ξ hf hu
            rw [Pi.smul_apply,hf,Hs.derivativeFrequency,hu,Pi.smul_apply,smul_comm]
            rfl }
        1 (fun f => by rw [one_mul]; exact Hs.norm_partialClass_le α f))

theorem partialDeriv_frequency (s : ℝ) (α : MultiIndex d)
    (f : Hs (s + ((∑ i, α i : ℕ):ℝ)) d E) :
    (partialDeriv s α E f).frequency =ᵐ[volume] Hs.derivativeFrequency α f :=
  (Hs.frequency_lower (by rw [add_sub_cancel_right] : s ≤ s + ((∑ i, α i : ℕ):ℝ) -
    ((∑ i, α i : ℕ):ℝ)) (Hs.partialClass α f)).trans (Hs.frequency_partialClass α f)

theorem partialDeriv_bound (s : ℝ) (α : MultiIndex d)
    (f : Hs (s + ((∑ i, α i : ℕ):ℝ)) d E) : ‖partialDeriv s α E f‖ ≤ ‖f‖ :=
  (Hs.norm_lower_le (by rw [add_sub_cancel_right] : s ≤ s + ((∑ i, α i : ℕ):ℝ) -
    ((∑ i, α i : ℕ):ℝ)) (Hs.partialClass α f)).trans (Hs.norm_partialClass_le α f)

theorem partialDeriv_weak [CompleteSpace E] (hs : 0 ≤ s) (α : MultiIndex d)
    (f : Hs (s + ((∑ i, α i : ℕ):ℝ)) d E) :
    HasWeakPartial ⊤ α (Hs.physical (add_nonneg hs (Nat.cast_nonneg _)) f)
      (Hs.physical hs (partialDeriv s α E f)) := by
  rw [Sobolev.weakPartial_fourier]
  refine ((Hs.fourier_physical hs _).trans (partialDeriv_frequency s α f)).trans ?_
  filter_upwards [Hs.fourier_physical (add_nonneg hs (Nat.cast_nonneg _)) f] with ξ hξ
  rw [hξ]
  rfl

end Curvature.Parabolic
