import Curvature.Parabolic.EnergySpace.Unique
import Curvature.Parabolic.Fourier.Operators

/-!
# The scalar parabolic energy spaces

Definition `st:parabolic:energy-space`. The unshifted heat
operator compares the two L² fields at order s. Spatial
inclusions are contractive and injective on both scalar fields.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Parabolic.Energy
open Sobolev (Hs)

variable {T : ℝ} (hT : 0 < T) (s : ℝ) (d : ℕ)

abbrev complexSpace :=
  space hT (Hs.lower (d := d) (E := ℂ) (by linarith : s ≤ s+1))
    (Hs.lower (by linarith : s+1 ≤ s+2))

abbrev complexZero :=
  zero hT (Hs.lower (d := d) (E := ℂ) (by linarith : s ≤ s+1))
    (Hs.lower (by linarith : s+1 ≤ s+2))

abbrev realSpace :=
  space hT (realLower (by linarith : s ≤ s+1) d ℝ)
    (realLower (by linarith : s+1 ≤ s+2) d ℝ)

abbrev realZero :=
  zero hT (realLower (by linarith : s ≤ s+1) d ℝ)
    (realLower (by linarith : s+1 ≤ s+2) d ℝ)

theorem complex_path_injective :
    Function.Injective (fun u : complexSpace hT s d => path u) :=
  path_injective (Hs.lower_injective _)

theorem real_path_injective :
    Function.Injective (fun u : realSpace hT s d => path u) :=
  path_injective (realLower_injective _)

variable {hT s d}

def complexEquation (u : complexSpace hT s d) (f : Square T (Hs s d ℂ)) : Prop :=
  velocity u - (laplace s d ℂ).compLpL 2 (μ T) (lift u) = f

def realEquation (u : realSpace hT s d) (f : Square T (Hs.realSpace s d ℝ)) : Prop :=
  velocity u - (realLaplace s d ℝ).compLpL 2 (μ T) (lift u) = f

end Curvature.Parabolic.Energy
