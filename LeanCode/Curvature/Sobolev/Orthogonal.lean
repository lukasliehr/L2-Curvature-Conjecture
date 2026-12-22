import Curvature.Sobolev.OrderZero
import Curvature.Sobolev.IntegralPlancherel

/-!
# Orthogonal changes of Sobolev coordinates

Lemma `st:fd004-1:graph-orthogonal`. Orthogonal pullback preserves
the radial weight and acts isometrically on the stored frequency
class. The integral transform on Schwartz inputs identifies its
physical action at every nonnegative order.
-/

open Filter MeasureTheory FourierTransform
noncomputable section

namespace Curvature.Sobolev.Orthogonal

open Hs (physical realPhysical realSpace)

variable {d : ℕ} (O : Domain d ≃ₗᵢ[ℝ] Domain d) {s : ℝ} {E : Type*} [NormedAddCommGroup E]

section Complex

variable [InnerProductSpace ℂ E]

def pull (s : ℝ) : Hs s d E →ₗᵢ[ℂ] Hs s d E :=
  let L := Hs.store s d E
  L.symm.toLinearIsometry.comp
    ((Lp.compMeasurePreservingₗᵢ ℂ O O.measurePreserving).comp L.toLinearIsometry)

theorem frequency (u : Hs s d E) :
    (pull O s u).frequency =ᵐ[volume] u.frequency ∘ O := by
  filter_upwards [Lp.coeFn_compMeasurePreserving u.stored O.measurePreserving] with ξ hξ
  change weight ξ ^ (-s) • (Lp.compMeasurePreserving O O.measurePreserving u.stored) ξ =
    weight (O ξ) ^ (-s) • u.stored (O ξ)
  rw [hξ]
  simp only [Function.comp_apply,weight,LinearIsometryEquiv.norm_map]

variable [CompleteSpace E]

theorem fourier_pull (u : L2Class d E) :
    𝓕 (Lp.compMeasurePreserving O O.measurePreserving u) =
      Lp.compMeasurePreserving O O.measurePreserving (𝓕 u) := by
  let T := Lp.compMeasurePreservingₗᵢ ℂ O O.measurePreserving (p := 2) (E := E)
  let U := (Lp.fourierTransformₗᵢ (Domain d) E).toContinuousLinearEquiv.toContinuousLinearMap
  have he : U ∘L T.toContinuousLinearMap = T.toContinuousLinearMap ∘L U := by
    apply fourier_extension_unique
    intro φ
    let f := φ.toLp 2 volume
    have hi : Integrable (f : Domain d → E) := φ.integrable.congr (φ.coeFn_toLp 2).symm
    have ht : ⇑(T f) =ᵐ[volume] (f : Domain d → E) ∘ O :=
      Lp.coeFn_compMeasurePreserving _ _
    have hi' := (O.measurePreserving.integrable_comp_of_integrable hi).congr ht.symm
    apply Lp.ext
    refine (fourier_class_eq_ae (T f) hi').trans (EventuallyEq.trans ?_
      (Lp.coeFn_compMeasurePreserving (𝓕 f) O.measurePreserving).symm)
    filter_upwards [O.measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (fourier_class_eq_ae f hi)] with ξ hξ
    rw [hξ,Real.fourier_congr_ae ht,Real.fourier_comp_linearIsometry,Function.comp_apply]
  exact DFunLike.congr_fun he u

theorem physical_pull (hs : 0 ≤ s) (u : Hs s d E) :
    physical hs (pull O s u) = Lp.compMeasurePreserving O O.measurePreserving (physical hs u) := by
  apply (Lp.fourierTransformₗᵢ (Domain d) E).injective
  change 𝓕 (physical hs (pull O s u)) = 𝓕 (Lp.compMeasurePreserving O O.measurePreserving (physical hs u))
  rw [fourier_pull]
  exact Lp.ext (((Hs.fourier_physical hs _).trans (frequency O u)).trans
    ((O.measurePreserving.quasiMeasurePreserving.ae_eq_comp (Hs.fourier_physical hs u).symm).trans
      (Lp.coeFn_compMeasurePreserving _ O.measurePreserving).symm))

theorem complex_one (u : Hs 1 d E) :
    ⇑(physical zero_le_one (pull O 1 u)) =ᵐ[volume] (physical zero_le_one u : Domain d → E) ∘ O ∧
    ‖pull O 1 u‖ = ‖u‖ := by
  rw [physical_pull]
  exact ⟨Lp.coeFn_compMeasurePreserving _ _,(pull O 1).norm_map _⟩

end Complex

section Real

variable [InnerProductSpace ℝ E]

theorem preserves_real (u : realSpace s d E) :
    pull O s u.val ∈ realSpace s d E := by
  rw [Hs.mem_realSpace_iff_ae _ (frequency O u.val)]
  have he := (Hs.mem_realSpace_iff_ae u.val (EventuallyEq.refl _ _)).mp u.property
  filter_upwards [O.measurePreserving.quasiMeasurePreserving.ae_eq_comp he] with ξ hξ
  simp only [Function.comp_apply,map_neg]
  exact hξ

def realPull (s : ℝ) : realSpace s d E →ₗᵢ[ℝ] realSpace s d E where
  toLinearMap := (((pull O s).toLinearMap.restrictScalars ℝ).comp
    (realSpace s d E).subtype).codRestrict _ (preserves_real O)
  norm_map' u := (pull O s).norm_map u.val

variable [FiniteDimensional ℝ E]

theorem realPhysical_pull (hs : 0 ≤ s) (u : realSpace s d E) :
    realPhysical hs (realPull O s u) =
      Lp.compMeasurePreserving O O.measurePreserving (realPhysical hs u) := by
  have h := Hs.realPhysical_embed hs (realPull O s u)
  change _ =ᵐ[volume] ⇑(physical hs (pull O s u.val)) at h
  rw [physical_pull] at h
  refine Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ O.measurePreserving).symm)
  have he := (h.trans (Lp.coeFn_compMeasurePreserving _ O.measurePreserving)).trans
    (O.measurePreserving.quasiMeasurePreserving.ae_eq_comp (Hs.realPhysical_embed hs u).symm)
  exact he.mono fun _ hx => Complexified.embed.injective hx

theorem real_one (u : realSpace 1 d E) :
    ⇑(realPhysical zero_le_one (realPull O 1 u)) =ᵐ[volume]
      (realPhysical zero_le_one u : Domain d → E) ∘ O ∧
    ‖realPull O 1 u‖ = ‖u‖ := by
  rw [realPhysical_pull]
  exact ⟨Lp.coeFn_compMeasurePreserving _ _,(realPull O 1).norm_map _⟩

end Real
end Curvature.Sobolev.Orthogonal
