import Curvature.Initial.Local.Maximal.Basic

/-!
# Orthogonal changes of the horizontal plane

For Lemma 53.30 (`st:fd067-2:transport`), act on the stored
weighted frequency class. The radial weight is invariant, so this
gives an isometry at every Sobolev order. The real symmetry in
frequency and the continuous inverse-transform representative both
transform by the same orthogonal map.
-/

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff Real
noncomputable section

namespace Curvature.Initial.Continuity.Transport
open Parabolic
open Parabolic.Graph (Field Label Plane)
open Sobolev (Hs Complexified weight)
local notation "rep" => Hs.realRepresentative

variable {s t : ℝ} (P : Plane ≃ₗᵢ[ℝ] Plane)

private def move (s : ℝ) : Hs s 2 (Complexified ℝ) →ₗᵢ[ℂ] Hs s 2 (Complexified ℝ) :=
  let L := Hs.store s 2 (Complexified ℝ)
  L.symm.toLinearIsometry.comp
    ((Lp.compMeasurePreservingₗᵢ ℂ P P.measurePreserving).comp L.toLinearIsometry)

private theorem move_frequency (f : Hs s 2 (Complexified ℝ)) :
    (move P s f).frequency =ᵐ[volume] f.frequency ∘ P := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f.stored P.measurePreserving] with ξ hξ
  change weight ξ ^ (-s) • (Lp.compMeasurePreserving P P.measurePreserving f.stored) ξ =
    weight (P ξ) ^ (-s) • f.stored (P ξ)
  rw [hξ]
  simp only [Function.comp_apply,weight,LinearIsometryEquiv.norm_map]

private theorem real_move (f : H s) : move P s f.val ∈ Hs.realSpace s 2 ℝ := by
  rw [Hs.mem_realSpace_iff_ae _ (move_frequency P f.val)]
  have he := (Hs.mem_realSpace_iff_ae f.val (EventuallyEq.refl _ _)).mp f.property
  filter_upwards [P.measurePreserving.quasiMeasurePreserving.ae_eq_comp he] with ξ hξ
  simp only [Function.comp_apply,map_neg]
  exact hξ

def pull (s : ℝ) : H s →L[ℝ] H s :=
  (((move P s).toContinuousLinearMap.restrictScalars ℝ) ∘L
    (Hs.realSpace s 2 ℝ).subtypeL).codRestrict _ (real_move P)

theorem pull_norm (f : H s) : ‖pull P s f‖ = ‖f‖ := (move P s).norm_map f.val

theorem pull_lower (h : s ≤ t) (f : H t) :
    realLower h 2 ℝ (pull P t f) = pull P s (realLower h 2 ℝ f) := by
  apply Subtype.ext
  apply Hs.frequency_ext
  exact ((realLower_frequency h (pull P t f)).trans (move_frequency P f.val)).trans
    ((P.measurePreserving.quasiMeasurePreserving.ae_eq_comp (realLower_frequency h f)).symm.trans
      (move_frequency P (realLower h 2 ℝ f).val).symm)

theorem pull_value (f : H s) (x : Plane) :
    rep (pull P s f) x = rep f (P x) := by
  apply congrArg (Complexified.realPart ℝ)
  change 𝓕⁻ (move P s f.val).frequency x = 𝓕⁻ f.val.frequency (P x)
  rw [← Real.fourierInv_comp_linearIsometry,Sobolev.fourierInv_integral,
    Sobolev.fourierInv_integral]
  exact Sobolev.kernel_integral_congr (move_frequency P f.val) _ _

def path {I : Set ℝ} (p : Continuation.Path I) : Continuation.Path I where
  order j s := pull P j (p.order j s)
  common j s hs := by rw [pull_lower,p.common j s hs]
  smooth j a b hab hi := (pull P j).contDiff.comp_contDiffOn (p.smooth j a b hab hi)

theorem path_value {I : Set ℝ} (p : Continuation.Path I) (s : ℝ) (y : Plane) :
    (path P p).height (s,y) = p.height (s,P y) :=
  congrArg (s + ·) (pull_value P (p.order 2 s) y)

end Curvature.Initial.Continuity.Transport
