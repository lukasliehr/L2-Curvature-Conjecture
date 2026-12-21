import Curvature.Initial.Selected.Background.Calculus
import Curvature.Initial.Selected.Background.Ordered
import Curvature.Initial.Selected.Background.Embedding
import Curvature.Fourier.Normalization.Weighted
import Curvature.Fourier.Normalization.Integral

/-!
# Background results for the selected phase

Remark 66.2 (`st:initial-bounds:selected-phase:background`).
The unitary Fourier transform uses angular frequency and the
normalizing half-density factor in the full dimension d. Its
Sobolev norm agrees with the given norm also on real arrays
embedded in the complex Hilbert space.
-/

open Filter MeasureTheory FourierTransform
open scoped ENNReal Real
noncomputable section

namespace Curvature.Initial.Selected.Background
open Sobolev (L2Class Domain Hs)
open Fourier.Normalization (frequency frequency_apply weighted_norm)

variable {E : Type*} [NormedAddCommGroup E] {d : ℕ} {s : ℝ}

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem normalization (f : L2Class d E) :
    ⇑(frequency f) =ᵐ[volume] fun ξ => (2 * π) ^ (-(d:ℝ)/2) • (𝓕 f) ((2 * π)⁻¹ • ξ) :=
  frequency_apply f

theorem complex_unitary (hs : 0 ≤ s) (u : Hs s d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^s) *
      ‖frequency (Hs.physical hs u) ξ‖ₑ^2) = ‖u‖ₑ^2 :=
  weighted_norm hs u

end Complex

theorem real_unitary [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hs : 0 ≤ s) (u : Hs.realSpace s d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+‖ξ‖^2)^s) *
      ‖frequency (Sobolev.embedL2 (Hs.realPhysical hs u)) ξ‖ₑ^2) = ‖u‖ₑ^2 := by
  rw [Hs.embedL2_realPhysical]
  exact weighted_norm hs u.val

end Curvature.Initial.Selected.Background
