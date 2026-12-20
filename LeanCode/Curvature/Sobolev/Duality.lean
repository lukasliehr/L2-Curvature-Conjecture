import Curvature.Sobolev.RealSpace
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Duality of opposite Sobolev orders

`st:fourier:duality` uses the sesquilinear pairing for complex vector
fields. In the scalar case a second conjugation turns this identification
into the complex-linear extension of the bilinear distribution action.
-/

noncomputable section

open MeasureTheory FourierTransform
open scoped SchwartzMap ComplexConjugate Real

namespace Curvature.Sobolev.Hs

variable {s : ℝ} {d : ℕ}

section Vector
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Riesz duality transported through the weighted frequency coordinates. -/
def duality (s : ℝ) (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : Hs (-s) d E ≃ₗᵢ⋆[ℂ] StrongDual ℂ (Hs s d E) :=
  ((store (-s) d E).trans (store s d E).symm).trans (InnerProductSpace.toDual ℂ _)

omit [CompleteSpace E] in
theorem pairing_cancel (v : Hs s d E) (f : Hs (-s) d E) (ξ : Domain d) :
    pairing ℂ (v.frequency ξ) (f.frequency ξ) = inner ℂ (f.stored ξ) (v.stored ξ) := by
  rw [← recover f, ← recover v, ← Complex.coe_smul, ← Complex.coe_smul,
    inner_smul_left, inner_smul_right, pairing, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, mul_comm (weight ξ ^ (-s)), weight_cancel,
    Complex.ofReal_one, one_mul]

omit [CompleteSpace E] in
theorem integrable_dual (v : Hs s d E) (f : Hs (-s) d E) :
    Integrable fun ξ ↦ pairing ℂ (v.frequency ξ) (f.frequency ξ) := by
  simp_rw [pairing_cancel]
  exact L2.integrable_inner _ _

/-- The order-paired inner product with the manuscript's first slot linear. -/
theorem duality_apply (f : Hs (-s) d E) (v : Hs s d E) :
    duality s d E f v = ∫ ξ, pairing ℂ (v.frequency ξ) (f.frequency ξ) := by
  simp_rw [pairing_cancel]
  exact L2.inner_def f.stored v.stored

theorem norm_duality_apply_le (f : Hs (-s) d E) (v : Hs s d E) :
    ‖duality s d E f v‖ ≤ ‖v‖ * ‖f‖ := by
  simpa only [LinearIsometryEquiv.norm_map, mul_comm] using (duality s d E f).le_opNorm v

end Vector

private def conjIso : ℂ ≃ₗᵢ⋆[ℂ] ℂ where
  toFun := conj
  invFun := conj
  map_add' := map_add _
  map_smul' c z := map_mul _ c z
  left_inv := star_star
  right_inv := star_star
  norm_map' := Complex.norm_conj

private def scalarJ : Hs s d ℂ →L⋆[ℂ] Hs s d ℂ :=
  let U := (store s d ℂ).toContinuousLinearEquiv
  let R := Lp.compMeasurePreservingₗᵢ ℂ Neg.neg
    (Measure.measurePreserving_neg (volume : Measure (Domain d))) (p := 2) (E := ℂ)
  U.symm.toContinuousLinearMap ∘SL
    conjIso.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume ∘SL
      (R.toContinuousLinearMap ∘L U.toContinuousLinearMap)

private theorem scalarJ_stored (f : Hs s d ℂ) :
    (scalarJ f).stored =ᵐ[volume] (fun ξ ↦ conj (f.stored (-ξ))) := by
  let hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  let g := Lp.compMeasurePreserving _ hn f.stored
  have he : (scalarJ f).stored =ᵐ[volume] (fun ξ ↦ conj (g ξ)) :=
    conjIso.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL g
  refine he.trans ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f.stored hn] with ξ hξ
  exact congrArg conj hξ

private theorem scalarJ_twice (f : Hs s d ℂ) : scalarJ (scalarJ f) = f := by
  let hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  apply (store s d ℂ).injective
  change (scalarJ (scalarJ f)).stored = f.stored
  apply Lp.ext
  filter_upwards [scalarJ_stored (scalarJ f), hn.quasiMeasurePreserving.ae_eq_comp
    (scalarJ_stored f)] with ξ hξ hξ'
  simp only [Function.comp_apply, neg_neg] at hξ'
  rw [hξ, hξ', starRingEnd_self_apply]

/-- Physical conjugation is conjugate reflection on frequency classes. -/
def scalarConj (s : ℝ) (d : ℕ) : Hs s d ℂ ≃ₗᵢ⋆[ℂ] Hs s d ℂ where
  toLinearMap := scalarJ.toLinearMap
  invFun := scalarJ
  left_inv := scalarJ_twice
  right_inv := scalarJ_twice
  norm_map' f := by
    let hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
    let g := Lp.compMeasurePreserving _ hn f.stored
    have he : ∀ᵐ ξ ∂volume, ‖(scalarJ f).stored ξ‖ = ‖g ξ‖ := by
      filter_upwards [scalarJ_stored f, Lp.coeFn_compMeasurePreserving f.stored hn]
        with ξ hξ hξ'
      rw [hξ, Complex.norm_conj]
      exact (congrArg norm hξ').symm
    change ‖(scalarJ f).stored‖ = ‖f.stored‖
    exact (le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.le))
      (Lp.norm_le_norm_of_ae_le (he.mono fun _ h ↦ h.ge))).trans
        (Lp.norm_compMeasurePreserving f.stored hn)

theorem scalarConj_frequency (f : Hs s d ℂ) :
    (scalarConj s d f).frequency =ᵐ[volume] (fun ξ ↦ conj (f.frequency (-ξ))) := by
  filter_upwards [scalarJ_stored f] with ξ hξ
  change (scalarJ f).frequency ξ = _
  rw [frequency, frequency, hξ, weight_neg, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]

theorem scalarConj_ofSchwartz (s : ℝ) (φ : 𝓢(Domain d, ℂ)) :
    scalarConj s d (ofSchwartz s φ) =
      ofSchwartz s (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ) := by
  let T := Complex.conjCLE.toContinuousLinearMap
  apply frequency_ext
  refine (scalarConj_frequency _).trans (Filter.EventuallyEq.trans ?_
    (frequency_ofSchwartz s _).symm)
  have hn := Measure.measurePreserving_neg (volume : Measure (Domain d))
  filter_upwards [hn.quasiMeasurePreserving.ae_eq_comp (frequency_ofSchwartz s φ)] with ξ hξ
  simp only [Function.comp_apply] at hξ
  rw [hξ]
  change T (𝓕 φ (-ξ)) = 𝓕 (SchwartzMap.postcompCLM T φ) ξ
  rw [SchwartzMap.fourier_coe, ← Real.fourierInv_eq_fourier_neg, fourierInv_integral,
    (schwartz_integrals _ ξ).1,
    ← T.integral_comp_comm (integrable_kernel_smul φ.integrable (2 * π) ξ)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x ↦ ?_
  change conj (kernel (2 * π) x ξ * φ x) = kernel (-2 * π) x ξ * conj (φ x)
  rw [map_mul, kernel_conj]

/-- The complex-linear scalar dual identification. -/
def bilinearDuality (s : ℝ) (d : ℕ) :
    Hs (-s) d ℂ ≃ₗᵢ[ℂ] StrongDual ℂ (Hs s d ℂ) :=
  (scalarConj (-s) d).trans (duality s d ℂ)

theorem bilinearDuality_apply (f : Hs (-s) d ℂ) (v : Hs s d ℂ) :
    bilinearDuality s d f v = ∫ ξ, v.frequency ξ * f.frequency (-ξ) := by
  rw [bilinearDuality, LinearIsometryEquiv.trans_apply, duality_apply]
  apply integral_congr_ae
  filter_upwards [scalarConj_frequency f] with ξ hξ
  rw [pairing, RCLike.inner_apply, hξ, starRingEnd_self_apply]

theorem bilinearDuality_action (f : Hs (-s) d ℂ) (φ : 𝓢(Domain d, ℂ)) :
    bilinearDuality s d f (ofSchwartz s φ) = action (-s) f φ := by
  rw [bilinearDuality_apply, action_integral]
  rw [← integral_neg_eq_self (fun ξ ↦ 𝓕 φ (-ξ) • f.frequency ξ) volume]
  apply integral_congr_ae
  filter_upwards [frequency_ofSchwartz s φ] with ξ hξ
  rw [hξ, neg_neg, smul_eq_mul]

theorem bilinearDuality_unique (f : Hs (-s) d ℂ) (T : StrongDual ℂ (Hs s d ℂ))
    (h : ∀ φ, T (ofSchwartz s φ) = action (-s) f φ) :
    T = bilinearDuality s d f :=
  DFunLike.coe_injective ((dense_ofSchwartz s).equalizer T.continuous
    (bilinearDuality s d f).continuous (funext fun φ ↦
      (h φ).trans (bilinearDuality_action f φ).symm))

end Curvature.Sobolev.Hs
