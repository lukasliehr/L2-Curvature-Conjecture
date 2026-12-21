import Curvature.Parabolic.Fourier.Basic

/-!
# Real Fourier derivatives with a specified target order

Both the order-shifting map and its restriction to a lower order
use the same multiplier. At nonnegative target order this gives
the weak derivative of the physical representative.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Domain L2Class Hs MultiIndex coordinateDirections directional weight Complexified)
variable {d : ℕ} {s t : ℝ} {E : Type*} [NormedAddCommGroup E]
open Sobolev (HasWeakPartial)

def realPartialOf (s t : ℝ) (α : MultiIndex d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (h : s + ((∑ i, α i : ℕ) : ℝ) ≤ t) :
    Hs.realSpace t d E →L[ℝ] Hs.realSpace s d E :=
  realLower (le_sub_iff_add_le.mpr h) d E ∘L Hs.derivativeOp t α

def realPartial (s : ℝ) (α : MultiIndex d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Hs.realSpace (s + ((∑ i, α i : ℕ) : ℝ)) d E →L[ℝ] Hs.realSpace s d E :=
  realPartialOf s _ α E le_rfl

variable [InnerProductSpace ℝ E]

theorem realPartialOf_bound (α : MultiIndex d) (h : s + ((∑ i, α i : ℕ) : ℝ) ≤ t)
    (f : Hs.realSpace t d E) : ‖realPartialOf s t α E h f‖ ≤ ‖f‖ :=
  (realLower_norm (le_sub_iff_add_le.mpr h) (Hs.derivativeOp t α f)).trans
    (Hs.derivativeOp_bound α f)

theorem realPartialOf_norm (s t : ℝ) (α : MultiIndex d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (h : s + ((∑ i, α i : ℕ) : ℝ) ≤ t) :
    ‖realPartialOf s t α E h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact realPartialOf_bound α h f

theorem realPartial_norm (s : ℝ) (α : MultiIndex d) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : ‖realPartial s α E‖ ≤ 1 :=
  realPartialOf_norm s _ α E le_rfl

theorem realPartialOf_frequency (α : MultiIndex d) (h : s + ((∑ i, α i : ℕ) : ℝ) ≤ t)
    (f : Hs.realSpace t d E) :
    (realPartialOf s t α E h f).val.frequency =ᵐ[volume] Hs.derivativeFrequency α f.val :=
  (realLower_frequency (le_sub_iff_add_le.mpr h) (Hs.derivativeOp t α f)).trans
    (Hs.frequency_partialClass α f.val)

theorem realPartial_frequency (s : ℝ) (α : MultiIndex d)
    (f : Hs.realSpace (s + ((∑ i, α i : ℕ) : ℝ)) d E) :
    (realPartial s α E f).val.frequency =ᵐ[volume] Hs.derivativeFrequency α f.val :=
  realPartialOf_frequency α le_rfl f

variable [FiniteDimensional ℝ E]

theorem realPartialOf_value (hs : (d:ℝ)/2 < s) (α : MultiIndex d)
    (h : s + ((∑ i, α i : ℕ) : ℝ) ≤ t) (f : Hs.realSpace t d E) :
    Hs.realRepresentative (realPartialOf s t α E h f) =
      directional (coordinateDirections α) (Hs.realRepresentative f) := by
  rw [realPartialOf,ContinuousLinearMap.comp_apply,realLower_value hs]
  exact (Hs.real_partial_representative (k := ∑ i, α i) (by linarith) f le_rfl).symm

theorem realPartial_value (hs : (d:ℝ)/2 < s) (α : MultiIndex d)
    (f : Hs.realSpace (s + ((∑ i, α i : ℕ) : ℝ)) d E) :
    Hs.realRepresentative (realPartial s α E f) =
      directional (coordinateDirections α) (Hs.realRepresentative f) :=
  realPartialOf_value hs α le_rfl f

theorem realPartialOf_weak (hs : 0 ≤ s) (α : MultiIndex d)
    (h : s + ((∑ i, α i : ℕ) : ℝ) ≤ t) (ht : 0 ≤ t) (f : Hs.realSpace t d E) :
    HasWeakPartial ⊤ α (Hs.realPhysical ht f) (Hs.realPhysical hs (realPartialOf s t α E h f)) := by
  rw [Sobolev.real_weakPartial_fourier,Hs.embedL2_realPhysical,Hs.embedL2_realPhysical]
  refine ((Hs.fourier_physical hs (realPartialOf s t α E h f).val).trans
    (realPartialOf_frequency α h f)).trans ?_
  filter_upwards [Hs.fourier_physical ht f.val] with ξ hξ
  rw [hξ]
  rfl

theorem realPartial_weak (hs : 0 ≤ s) (α : MultiIndex d)
    (f : Hs.realSpace (s + ((∑ i, α i : ℕ) : ℝ)) d E) :
    HasWeakPartial ⊤ α (Hs.realPhysical (add_nonneg hs (Nat.cast_nonneg _)) f)
      (Hs.realPhysical hs (realPartial s α E f)) :=
  realPartialOf_weak hs α le_rfl _ f

end Curvature.Parabolic
