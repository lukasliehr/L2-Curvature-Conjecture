import Curvature.Sharp.Resolution.Finite
import Curvature.Sobolev.Duality

/-!
# Scalar conjugation on the common Fourier realization

Remark 23.2. The isometric conjugate reflection is already
defined on every Sobolev order. Identify it on the physical
order-zero space by density, then commute it with each real
even symbol.
-/

open Filter MeasureTheory Metric Set FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate
noncomputable section

namespace Curvature.Sharp

open Sobolev (L2Class Hs weight weight_pos)

open scoped SchwartzMap

variable {N j : ℕ} {u : L2Class 2 ℂ} {s : ℝ}

def conjugateL2 : L2Class 2 ℂ →L[ℝ] L2Class 2 ℂ :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

theorem conjugateL2_eq (f : L2Class 2 ℂ) : conjugateL2 f = star f := by
  apply Lp.ext
  exact (Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL f).trans (Lp.coeFn_star f).symm

theorem conjugate_zero (f : H 0 ℂ) :
    Hs.zeroEquiv 2 ℂ (Hs.scalarConj 0 2 f) = star (Hs.zeroEquiv 2 ℂ f) := by
  rw [← conjugateL2_eq]
  refine (Hs.dense_ofSchwartz 0).induction_on f (isClosed_eq ?_ ?_) ?_
  · exact (Hs.zeroEquiv 2 ℂ).continuous.comp (Hs.scalarConj 0 2).continuous
  · exact conjugateL2.continuous.comp (Hs.zeroEquiv 2 ℂ).continuous
  · intro φ
    rw [Hs.scalarConj_ofSchwartz,← Hs.physical_zero,← Hs.physical_zero,
      Hs.physical_ofSchwartz,Hs.physical_ofSchwartz]
    rw [conjugateL2_eq]
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (φ.toLp 2),φ.coeFn_toLp 2,
      (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap φ).coeFn_toLp 2] with x hs hx hy
    rw [hs,hy,Pi.star_apply,hx]
    rfl

theorem fourier_star (u : L2Class 2 ℂ) :
    (𝓕 (star u) : L2Class 2 ℂ) =ᵐ[volume] fun ξ => conj ((𝓕 u : L2Class 2 ℂ) (-ξ)) := by
  let f := (Hs.zeroEquiv 2 ℂ).symm u
  have he : Hs.zeroEquiv 2 ℂ f = u := (Hs.zeroEquiv 2 ℂ).apply_symm_apply _
  have hh := Hs.fourier_physical le_rfl f
  have hc := Hs.fourier_physical le_rfl (Hs.scalarConj 0 2 f)
  rw [Hs.physical_zero,he] at hh
  rw [Hs.physical_zero,conjugate_zero,he] at hc
  refine hc.trans ((Hs.scalarConj_frequency f).trans ?_)
  exact ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hh.symm).fun_comp conj

theorem Localized.star (h : Localized N j u) : Localized N j (star u) := by
  have hn := Measure.measurePreserving_neg (volume : Measure X)
  filter_upwards [fourier_star u,hn.quasiMeasurePreserving.ae h] with ξ hξ he
  intro ho
  rw [hξ,he (by simpa using ho),map_zero]

theorem localized_star_iff : Localized N j (star u) ↔ Localized N j u :=
  ⟨fun h => by simpa only [star_star] using h.star,fun h => h.star⟩

theorem norm_star_l2 (u : L2Class 2 ℂ) : ‖star u‖ = ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [Lp.coeFn_star u] with x hx
  rw [hx,Pi.star_apply,norm_star]

theorem enorm_star_l2 (u : L2Class 2 ℂ) : ‖star u‖ₑ = ‖u‖ₑ := by
  rw [← ofReal_norm,← ofReal_norm,norm_star_l2]

end Curvature.Sharp
