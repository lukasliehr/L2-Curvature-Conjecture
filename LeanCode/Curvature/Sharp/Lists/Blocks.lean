import Curvature.Sharp.Lists.Conjugate
import Curvature.Sharp.Resolution.Data

/-!
# Conjugation of the block maps and scalar norms

These identities use all Sobolev orders and all mixed and block
exponents. Conjugation of the Bochner class acts on its slices
through the conjugate-reflected Fourier representative.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

variable (C : Cutoff) {s T : ℝ} {N j : ℕ}

theorem block_conj (j : ℕ) (f : H s ℂ) :
    block C j (Hs.scalarConj s 2 f) = star (block C j f) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  apply Lp.ext
  refine (block_fourier C j _).trans (EventuallyEq.trans ?_ (fourier_star _).symm)
  have hn := Measure.measurePreserving_neg (volume : Measure X)
  filter_upwards [Hs.scalarConj_frequency f,hn.quasiMeasurePreserving.ae_eq_comp (block_fourier C j f)]
    with ξ hf hξ
  simp only [Function.comp_apply] at hξ
  rw [hf,hξ,p_neg,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]

theorem enlarged_conj (N j : ℕ) (f : H s ℂ) :
    enlarged C N j (Hs.scalarConj s 2 f) = star (enlarged C N j f) := by
  apply (Lp.fourierTransformₗᵢ X ℂ).injective
  apply Lp.ext
  refine (enlarged_fourier C N j _).trans (EventuallyEq.trans ?_ (fourier_star _).symm)
  have hn := Measure.measurePreserving_neg (volume : Measure X)
  filter_upwards [Hs.scalarConj_frequency f,
    hn.quasiMeasurePreserving.ae_eq_comp (enlarged_fourier C N j f)] with ξ hf hξ
  simp only [Function.comp_apply] at hξ
  rw [hf,hξ,wide_neg,Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]

theorem project_star (j : ℕ) (u : L2Class 2 ℂ) :
    project C j (star u) = star (project C j u) := by
  let f := (Hs.zeroEquiv 2 ℂ).symm u
  have he : Hs.zeroEquiv 2 ℂ f = u := (Hs.zeroEquiv 2 ℂ).apply_symm_apply _
  have hh : (Hs.zeroEquiv 2 ℂ).symm (star u) = Hs.scalarConj 0 2 f := by
    apply (Hs.zeroEquiv 2 ℂ).injective
    rw [LinearIsometryEquiv.apply_symm_apply,conjugate_zero,he]
  change block C j ((Hs.zeroEquiv 2 ℂ).symm (star u)) = star (block C j f)
  rw [hh,block_conj]

theorem widen_star (N j : ℕ) (u : L2Class 2 ℂ) :
    widen C N j (star u) = star (widen C N j u) := by
  let f := (Hs.zeroEquiv 2 ℂ).symm u
  have he : Hs.zeroEquiv 2 ℂ f = u := (Hs.zeroEquiv 2 ℂ).apply_symm_apply _
  have hh : (Hs.zeroEquiv 2 ℂ).symm (star u) = Hs.scalarConj 0 2 f := by
    apply (Hs.zeroEquiv 2 ℂ).injective
    rw [LinearIsometryEquiv.apply_symm_apply,conjugate_zero,he]
  change enlarged C N j ((Hs.zeroEquiv 2 ℂ).symm (star u)) = star (enlarged C N j f)
  rw [hh,enlarged_conj]

theorem hSize_reflected (s : ℝ) (u : X → ℂ) :
    hSize s (fun ξ => conj (u (-ξ))) = hSize s u := by
  have hn := Measure.measurePreserving_neg (volume : Measure X)
  let v := fun ξ => weight ξ ^ s • u ξ
  unfold hSize
  have he : eLpNorm (v ∘ Neg.neg) 2 volume = eLpNorm v 2 volume := by
    rw [← measurableEmbedding_neg.eLpNorm_map_measure,hn.map_eq]
  refine (eLpNorm_congr_norm_ae (g := v ∘ Neg.neg) ?_).trans he
  filter_upwards with ξ
  simp only [v,Function.comp_apply,Sobolev.weight_neg,norm_smul,Complex.norm_conj]

theorem hSize_conj (s : ℝ) {r : ℝ} (f : H r ℂ) :
    hSize s (Hs.scalarConj r 2 f).frequency = hSize s f.frequency := by
  rw [hSize_congr s (Hs.scalarConj_frequency f),hSize_reflected]

theorem tx_star (T : ℝ) (q p : ℝ≥0∞) (u : ℝ × X → ℂ) : tx T q p (star u) = tx T q p u := by
  refine eLpNorm_congr_ae (.of_forall fun _ => ?_)
  exact eLpNorm_star

theorem xt_star (T : ℝ) (p q : ℝ≥0∞) (u : ℝ × X → ℂ) : xt T p q (star u) = xt T p q u := by
  refine eLpNorm_congr_ae (.of_forall fun _ => ?_)
  exact eLpNorm_star

theorem Q_star (T : ℝ) (u : ℝ × X → ℂ) : Q T (star u) = Q T u := xt_star T _ _ u

theorem SlabLocalized.star {u : ℝ × X → ℂ} (h : SlabLocalized T N j u) :
    SlabLocalized T N j (star u) := by
  refine ⟨h.1.star,?_⟩
  filter_upwards [h.2] with t ht
  obtain ⟨f,hf,hl⟩ := ht
  exact ⟨Star.star f,(Lp.coeFn_star f).trans (hf.fun_comp (Star.star : ℂ → ℂ)),hl.star⟩

theorem spatialBesov_conj (f : H s ℂ) :
    spatialBesov C (Hs.scalarConj s 2 f) = spatialBesov C f := by
  simp only [spatialBesov,block_conj,enorm_star_l2]

def conjugateD (T : ℝ) : D T ℂ →L⋆[ℂ] D T ℂ :=
  (Hs.scalarConj (-2) 2).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 1 (time T)

theorem conjugateD_ae (h : D T ℂ) :
    ⇑(conjugateD T h) =ᵐ[time T] fun t => Hs.scalarConj (-2) 2 (h t) :=
  (Hs.scalarConj (-2) 2).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL h

theorem blockSize_conj (q : ℝ≥0∞) (h : D T ℂ) (j : ℕ) :
    blockSize C q (conjugateD T h) j = blockSize C q h j := by
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [conjugateD_ae h] with t ht
  rw [ht,block_conj,norm_star_l2]

theorem besov_conj (q : ℝ≥0∞) (s : ℝ) (a : ℝ≥0∞) (h : D T ℂ) :
    besov C q s a (conjugateD T h) = besov C q s a h := by
  simp only [besov,blockSize_conj]

end Curvature.Sharp
