import Curvature.Parabolic.Fourier.Components

/-!
# Physical components below the evaluation threshold

A finite-dimensional coordinate map commutes with the physical
L² realization at every nonnegative order. Above the embedding
threshold this follows pointwise. Approximation by the real
Schwartz core gives the remaining orders.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace SchwartzMap LineDeriv BoundedContinuousFunction
noncomputable section

namespace Curvature.Parabolic
open Sobolev (Complexified Hs Domain weight weight_pos axis)
open Sobolev.Complexified (realPart embed ofPair)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {s t : ℝ} {d : ℕ}

theorem map_lower (h : s ≤ t) (A : E →L[ℝ] F) (u : Hs.realSpace t d E) :
    map s d A (realLower h d E u) = realLower h d F (map t d A u) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  refine (map_frequency A _).trans (EventuallyEq.trans ?_
    ((realLower_frequency h _).trans (map_frequency A u)).symm)
  exact (realLower_frequency h u).mono fun _ hz => congrArg (Components.lift A) hz

theorem lower_physical (hs : 0 ≤ s) (h : s ≤ t) (u : Hs.realSpace t d E) :
    Hs.realPhysical hs (realLower h d E u) = Hs.realPhysical (hs.trans h) u := by
  apply Sobolev.embedL2_injective
  rw [Hs.embedL2_realPhysical,Hs.embedL2_realPhysical]
  change Hs.physical hs (Hs.lower h u.val) = _
  simp only [Hs.physical,ContinuousLinearMap.comp_apply,Hs.lower_trans]

private theorem map_high (hs : 0 ≤ s) (ht : (d:ℝ)/2 < s) (A : E →L[ℝ] F)
    (u : Hs.realSpace s d E) :
    Hs.realPhysical hs (map s d A u) = A.compLpL 2 volume (Hs.realPhysical hs u) := by
  apply Lp.ext
  refine (Hs.realRepresentative_ae ht _ hs).symm.trans
    (EventuallyEq.trans ?_ (A.coeFn_compLpL _).symm)
  filter_upwards [Hs.realRepresentative_ae ht u hs] with x hx
  rw [map_value ht,hx]

theorem map_physical (hs : 0 ≤ s) (A : E →L[ℝ] F) (u : Hs.realSpace s d E) :
    Hs.realPhysical hs (map s d A u) = A.compLpL 2 volume (Hs.realPhysical hs u) := by
  have he : Hs.realPhysical hs ∘ map s d A = (A.compLpL 2 volume) ∘ Hs.realPhysical hs := by
    refine (Hs.dense_ofRealSchwartz s).equalizer ((Hs.realPhysical hs).continuous.comp
      (map s d A).continuous) ((A.compLpL 2 volume).continuous.comp
        (Hs.realPhysical hs).continuous) ?_
    funext φ
    let t := s + (d:ℝ)/2 + 1
    have ht : (d:ℝ)/2 < t := by unfold t; linarith
    have h : s ≤ t := by unfold t; linarith [Nat.cast_nonneg (α := ℝ) d]
    have hl : realLower h d E (Hs.ofRealSchwartz t φ) = Hs.ofRealSchwartz s φ :=
      Subtype.ext (Hs.lower_ofSchwartz h _)
    simp only [Function.comp_apply,← hl,map_lower,lower_physical,map_high (hs.trans h) ht]
  exact congrFun he _

theorem disassemble_physical (hs : 0 ≤ s) {ι : Type*} [Fintype ι]
    (u : Hs.realSpace s d (EuclideanSpace ℝ ι)) (i : ι) :
    ⇑(Hs.realPhysical hs (disassemble s d ι u i)) =ᵐ[volume]
      fun x => Hs.realPhysical hs u x i := by
  change ⇑(Hs.realPhysical hs (map s d (EuclideanSpace.proj i) u)) =ᵐ[volume] _
  rw [map_physical]
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).coeFn_compLpL _

end Curvature.Parabolic
