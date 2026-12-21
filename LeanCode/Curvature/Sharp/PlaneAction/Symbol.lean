import Curvature.Sharp.Setting.Basic

/-!
# Weighted multipliers on the plane

For Lemma 23.4 the symbol acts on the common Fourier representative.
The linear map is constructed using the stored weighted L² class.
No input in a negative-order space is presumed to be in L².
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

def factor (s : ℝ) (b : X → ℂ) (ξ : X) := weight ξ ^ (-s) • b ξ

def symbolNorm (s : ℝ) (b : X → ℂ) := (eLpNorm (factor s b) ⊤ volume).toReal

structure Symbol (s : ℝ) (b : X → ℂ) : Prop where
  measurable : Measurable b
  finite : eLpNorm (factor s b) ⊤ volume < ⊤

namespace Symbol

variable {s r : ℝ} {b c : X → ℂ}

theorem mem (h : Symbol s b) : MemLp (factor s b) ⊤ :=
  ⟨Sobolev.weighted_measurable (-s) h.measurable.aestronglyMeasurable,h.finite⟩

theorem limit (h : Symbol s b) : ∀ᵐ ξ ∂volume, ‖factor s b ξ‖ ≤ symbolNorm s b := by
  filter_upwards [enorm_ae_le_eLpNormEssSup (factor s b) volume] with ξ hξ
  exact (toReal_enorm _).symm.trans_le (ENNReal.toReal_mono h.finite.ne hξ)

theorem of_bound (hb : Measurable b) {C : ℝ}
    (h : ∀ᵐ ξ ∂volume, ‖factor s b ξ‖ ≤ C) : Symbol s b :=
  ⟨hb,(eLpNormEssSup_le_of_ae_bound h).trans_lt ENNReal.ofReal_lt_top⟩

theorem norm_nonneg (s : ℝ) (b : X → ℂ) : 0 ≤ symbolNorm s b := ENNReal.toReal_nonneg

theorem norm_bound {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᵐ ξ ∂volume, ‖factor s b ξ‖ ≤ C) : symbolNorm s b ≤ C :=
  ENNReal.toReal_le_of_le_ofReal hc (eLpNormEssSup_le_of_ae_bound h)

variable (h : Symbol s b)

def transform (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    H s E →L[ℂ] L2Class 2 E :=
  let B := ContinuousLinearMap.lsmul ℂ (E := E) ℂ
  B.holderL volume ⊤ 2 2 (h.mem.toLp _) ∘L
    (Hs.store s 2 E).toContinuousLinearEquiv.toContinuousLinearMap

def apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    H s E →L[ℂ] L2Class 2 E :=
  (Lp.fourierTransformₗᵢ X E).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L h.transform E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem stored (f : H s E) : ⇑(h.transform E f) =ᵐ[volume]
    fun ξ => factor s b ξ • f.stored ξ := by
  let B := ContinuousLinearMap.lsmul ℂ (E := E) ℂ
  have he := B.coeFn_holder (r := 2) (h.mem.toLp _) f.stored
  filter_upwards [he,h.mem.coeFn_toLp] with ξ hξ hh
  exact hξ.trans (congrArg (· • f.stored ξ) hh)

theorem transform_eq (f : H s E) : ⇑(h.transform E f) =ᵐ[volume]
    fun ξ => b ξ • f.frequency ξ := by
  filter_upwards [h.stored f] with ξ hξ
  rw [hξ,factor,Hs.frequency,smul_assoc,smul_comm]

variable [CompleteSpace E]

theorem fourier_eq (f : H s E) : 𝓕 (h.apply E f) = h.transform E f :=
  fourier_fourierInv_eq _

theorem fourier (f : H s E) : (𝓕 (h.apply E f) : L2Class 2 E) =ᵐ[volume]
    fun ξ => b ξ • f.frequency ξ := by
  rw [h.fourier_eq]
  exact h.transform_eq f

theorem congr (hc : Symbol r c) (f : H s E) (g : H r E)
    (he : (fun ξ => b ξ • f.frequency ξ) =ᵐ[volume] fun ξ => c ξ • g.frequency ξ) :
    h.apply E f = hc.apply E g := by
  apply (Lp.fourierTransformₗᵢ X E).injective
  exact Lp.ext ((h.fourier f).trans (he.trans (hc.fourier g).symm))

theorem norm_eq (f : H s E) :
    ‖h.apply E f‖ₑ = eLpNorm (fun ξ => b ξ • f.frequency ξ) 2 volume := by
  rw [← eLpNorm_congr_ae (h.transform_eq f),← Lp.enorm_def]
  exact (Lp.fourierTransformₗᵢ X E).symm.enorm_map _

theorem norm_le (f : H s E) : ‖h.apply E f‖ ≤ symbolNorm s b * ‖f‖ := by
  refine ((Lp.fourierTransformₗᵢ X E).symm.norm_map _).trans_le ?_
  change ‖h.transform E f‖ ≤ symbolNorm s b * ‖f.stored‖
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h.stored f,h.limit] with ξ hξ hξ'
  rw [hξ,norm_smul]
  exact mul_le_mul_of_nonneg_right hξ' (_root_.norm_nonneg _)

theorem norm_apply_le : ‖h.apply E‖ ≤ symbolNorm s b :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _ _) h.norm_le

def operator (hb : Symbol 0 b) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] : L2Class 2 E →L[ℂ] L2Class 2 E :=
  hb.apply E ∘L (Hs.zeroEquiv 2 E).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem operator_fourier (hb : Symbol 0 b) (u : L2Class 2 E) :
    (𝓕 (hb.operator E u) : L2Class 2 E) =ᵐ[volume] fun ξ => b ξ • (𝓕 u : L2Class 2 E) ξ := by
  refine (hb.fourier ((Hs.zeroEquiv 2 E).symm u)).trans ?_
  have hh := Hs.fourier_physical le_rfl ((Hs.zeroEquiv 2 E).symm u)
  rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply] at hh
  exact hh.symm.mono fun ξ hξ => congrArg (b ξ • ·) hξ

end Symbol
end Curvature.Sharp
