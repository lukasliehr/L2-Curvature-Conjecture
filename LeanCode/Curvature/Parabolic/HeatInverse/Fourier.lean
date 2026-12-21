import Curvature.Parabolic.HeatInverse.Fourier.Pairing

/-!
# Projection models for the unshifted heat equation

For Corollary 20.6 (`sc:parabolic:heat-inverse`) both the complex
scale and its real fixed subspace use the same spectral cutoff.
No extra terminal or initial data are imposed on the forcing.
-/

open Set Filter MeasureTheory FourierTransform
open scoped ENNReal Real Topology InnerProductSpace ComplexConjugate
noncomputable section

namespace Curvature.Parabolic.HeatInverse
open Sobolev (Domain Hs weight weight_pos Complexified)

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {s : ℝ}


open Spectral

def model (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    Model (Hs.lower (by linarith : s ≤ s+1) (d := d) (E := E))
      (Hs.lower (by linarith : s+1 ≤ s+2)) (-laplace s d E) where
  P := projection s d E
  L := lift s d E
  contract := contract
  strong := strong
  middle := middle
  lift := inclusion
  project := lifted
  commute n z := by
    rw [neg_apply,neg_apply,map_neg,laplace_commute]
  symmetric := symmetric
  nonnegative := nonnegative
  first z := by rw [Hs.lower_trans]; exact first z
  second z := by rw [Hs.lower_trans]; exact second z

def complexModel (s : ℝ) (d : ℕ) :
    Model (Hs.lower (by linarith : s ≤ s+1) (d := d) (E := ℂ))
      (Hs.lower (by linarith : s+1 ≤ s+2)) (-laplace s d ℂ) :=
  model s d ℂ

namespace Spectral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def realProjection (s : ℝ) (d : ℕ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) : Hs.realSpace s d F →L[ℝ] Hs.realSpace s d F :=
  (low_symbol s d n).realOp (low_real n) F

theorem realProjection_selfAdjoint (n : ℕ) (x y : Hs.realSpace s d F) :
    ⟪realProjection s d F n x,y⟫_ℝ = ⟪x,realProjection s d F n y⟫_ℝ :=
  congrArg Complex.re (projection_selfAdjoint n x.val y.val)

theorem lift_real (n : ℕ) (x : Hs.realSpace s d F) :
    lift s d (Complexified F) n x.val ∈ Hs.realSpace (s+2) d F := by
  apply (Hs.mem_realSpace_iff_ae _ (lift_frequency n x.val)).mpr
  filter_upwards [(Hs.mem_realSpace_iff_ae _ EventuallyEq.rfl).mp x.property] with ξ hξ
  rw [Complexified.conjugate_smul,low_real,starRingEnd_self_apply,hξ]

def realLift (s : ℝ) (d : ℕ) (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (n : ℕ) : Hs.realSpace s d F →L[ℝ] Hs.realSpace (s+2) d F :=
  (((lift s d (Complexified F) n).restrictScalars ℝ) ∘L
    (Hs.realSpace s d F).subtypeL).codRestrict _ (lift_real n)

theorem real_band_bounds (n : ℕ) (x : Hs.realSpace s d F) :
    ‖(-realLaplace s d F) (realLift s d F n x)‖ ≤ (n:ℝ) * ‖x‖ ∧
    ‖realLower (by linarith : s+1 ≤ s+2) d F (realLift s d F n x)‖ ≤ Real.sqrt n * ‖x‖ :=
  band_bounds n x.val

theorem realStrong (x : Hs.realSpace s d F) :
    Tendsto (fun n => realProjection s d F n x) atTop (𝓝 x) :=
  tendsto_subtype_rng.mpr (strong x.val)

theorem realMiddle (x : Hs.realSpace (s+1) d F) :
    Tendsto (fun n => realLower (by linarith : s+1 ≤ s+2) d F
      (realLift s d F n (realLower (by linarith : s ≤ s+1) d F x))) atTop (𝓝 x) :=
  tendsto_subtype_rng.mpr (middle x.val)

end Spectral

def realModel (s : ℝ) (d : ℕ) :
    Model (realLower (by linarith : s ≤ s+1) d ℝ)
      (realLower (by linarith : s+1 ≤ s+2) d ℝ) (-realLaplace s d ℝ) where
  P := realProjection s d ℝ
  L := realLift s d ℝ
  contract n x := (model s d (Complexified ℝ)).contract n x.val
  strong := realStrong
  middle := realMiddle
  lift n x := Subtype.ext ((model s d (Complexified ℝ)).lift n x.val)
  project n x := Subtype.ext ((model s d (Complexified ℝ)).project n x.val)
  commute n z := Subtype.ext ((model s d (Complexified ℝ)).commute n z.val)
  symmetric n x y := (model s d (Complexified ℝ)).symmetric n x.val y.val
  nonnegative n x := (model s d (Complexified ℝ)).nonnegative n x.val
  first z := (model s d (Complexified ℝ)).first z.val
  second z := (model s d (Complexified ℝ)).second z.val

end Curvature.Parabolic.HeatInverse
