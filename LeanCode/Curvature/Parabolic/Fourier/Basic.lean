import Curvature.Sobolev.RealOperators
import Curvature.Sobolev.RealSobolev

/-!
# Real order changes and the parabolic scalar convention

Use the real fixed subspaces of the common weighted Fourier
realization. No second choice of L² measure or pairing is needed.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]

abbrev H (s : ℝ) := Hs.realSpace s 2 ℝ
abbrev Mat := EuclideanSpace ℝ (Fin 2 × Fin 2)

def realLower (h : s ≤ t) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Hs.realSpace t d E →L[ℝ] Hs.realSpace s d E :=
  (((Hs.lower h).restrictScalars ℝ) ∘L (Hs.realSpace t d E).subtypeL).codRestrict _
    (fun f => Hs.lower_mem_realSpace h f.property)

variable [InnerProductSpace ℝ E]

theorem realLower_frequency (h : s ≤ t) (f : Hs.realSpace t d E) :
    (realLower h d E f).val.frequency =ᵐ[volume] f.val.frequency :=
  Hs.frequency_lower h f.val

theorem realLower_norm (h : s ≤ t) (f : Hs.realSpace t d E) :
    ‖realLower h d E f‖ ≤ ‖f‖ := Hs.norm_lower_le h f.val

theorem realLower_injective (h : s ≤ t) :
    Function.Injective (realLower h d E) :=
  fun _ _ he => Subtype.ext (Hs.lower_injective h (congrArg Subtype.val he))

theorem realLower_trans {r : ℝ} (h : r ≤ s) (h' : s ≤ t) (f : Hs.realSpace t d E) :
    realLower h d E (realLower h' d E f) = realLower (h.trans h') d E f :=
  Subtype.ext (Hs.lower_trans h h' f.val)

theorem realLower_self (f : Hs.realSpace s d E) : realLower le_rfl d E f = f :=
  Subtype.ext (Hs.frequency_ext (realLower_frequency le_rfl f))

theorem realLower_value [FiniteDimensional ℝ E] (_hs : (d:ℝ)/2 < s) (h : s ≤ t)
    (f : Hs.realSpace t d E) :
    Hs.realRepresentative (realLower h d E f) = Hs.realRepresentative f := by
  have he : (realLower h d E f).val.representative = f.val.representative := by
    funext x
    rw [Hs.representative_integral,Hs.representative_integral]
    exact Sobolev.kernel_integral_congr (realLower_frequency h f) _ _
  rw [Hs.realRepresentative,Hs.realRepresentative,he]

end Curvature.Parabolic
