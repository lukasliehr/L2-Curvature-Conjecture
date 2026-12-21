import Curvature.Sharp.PlaneAction.Symbol
import Curvature.Sobolev.RealInteger
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Adjoint and real restrictions of plane multipliers

For Lemma 23.4, conjugation of the symbol implements the adjoint
in the complex space. Hermitian symmetry of the symbol preserves
the fixed real subspace, even for an input of negative order.
-/

open Filter MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal ContDiff Topology Real ComplexConjugate SchwartzMap
noncomputable section

namespace Curvature.Sharp

open Sobolev (Domain L2Class Hs weight Complexified)

open Sobolev (embedL2)

def SymmetricSymbol (b : X → ℂ) : Prop :=
  ∀ᵐ ξ ∂volume, b (-ξ) = conj (b ξ)

namespace Symbol

variable {b : X → ℂ} {s : ℝ}

theorem conjugated (h : Symbol s b) : Symbol s (fun ξ => conj (b ξ)) := by
  refine ⟨Complex.continuous_conj.measurable.comp h.measurable,?_⟩
  refine (eLpNorm_congr_norm_ae (g := factor s b) ?_).trans_lt h.finite
  exact .of_forall fun ξ => by simp only [factor,norm_smul,Complex.norm_conj]

theorem symmetric_conj (h : SymmetricSymbol b) : SymmetricSymbol (fun ξ => conj (b ξ)) :=
  h.mono fun _ he => congrArg (conj : ℂ → ℂ) he

theorem adjoint (h : Symbol 0 b) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    ContinuousLinearMap.adjoint (h.operator E) = h.conjugated.operator E := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  rw [← Lp.inner_fourier_eq (h.conjugated.operator E u) v,
    ← Lp.inner_fourier_eq u (h.operator E v),L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.conjugated.operator_fourier u,h.operator_fourier v] with ξ hu hv
  rw [hu,hv,inner_smul_left,inner_smul_right,starRingEnd_self_apply]

theorem to_zero (h : Symbol s b) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (u : H s E) :
    ((Hs.zeroEquiv 2 E).symm (h.apply E u)).frequency =ᵐ[volume]
      fun ξ => b ξ • u.frequency ξ := by
  have hh := Hs.fourier_physical le_rfl ((Hs.zeroEquiv 2 E).symm (h.apply E u))
  rw [Hs.physical_zero,LinearIsometryEquiv.apply_symm_apply] at hh
  exact hh.symm.trans (h.fourier u)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : Symbol s b) (hs : SymmetricSymbol b)

include hs in
omit [FiniteDimensional ℝ E] in
theorem preserves (u : Hs.realSpace s 2 E) :
    (Hs.zeroEquiv 2 (Complexified E)).symm (h.apply _ u.val) ∈ Hs.realSpace 0 2 E := by
  apply (Hs.mem_realSpace_iff_ae _ (h.to_zero u.val)).mpr
  have he := (Hs.mem_realSpace_iff_ae u.val EventuallyEq.rfl).mp u.property
  filter_upwards [he,hs] with ξ hξ hb
  rw [Complexified.conjugate_smul,hb,starRingEnd_self_apply,hξ]

def onReal (h : Symbol s b) (hs : SymmetricSymbol b)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Hs.realSpace s 2 E →L[ℝ] Hs.realSpace 0 2 E :=
  let Z := ((Hs.zeroEquiv 2 (Complexified E)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    ∘L h.apply (Complexified E)).restrictScalars ℝ
  (Z ∘L (Hs.realSpace s 2 E).subtypeL).codRestrict _ (fun u => h.preserves hs u)

def realApply (h : Symbol s b) (hs : SymmetricSymbol b)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Hs.realSpace s 2 E →L[ℝ] L2Class 2 E :=
  Hs.realPhysical le_rfl ∘L h.onReal hs E

theorem embed_realApply (u : Hs.realSpace s 2 E) :
    embedL2 (h.realApply hs E u) = h.apply (Complexified E) u.val := by
  rw [realApply,ContinuousLinearMap.comp_apply,Hs.embedL2_realPhysical,Hs.physical_zero]
  exact LinearIsometryEquiv.apply_symm_apply _ _

def realOperator (h : Symbol 0 b) (hs : SymmetricSymbol b)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    L2Class 2 E →L[ℝ] L2Class 2 E :=
  h.realApply hs E ∘L (Hs.realZeroEquiv 2 E).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem embed_realOperator (h : Symbol 0 b) (hs : SymmetricSymbol b) (u : L2Class 2 E) :
    embedL2 (h.realOperator hs E u) = h.operator (Complexified E) (embedL2 u) := by
  let v := (Hs.realZeroEquiv 2 E).symm u
  have he : Hs.realPhysical le_rfl v = u := (Hs.realZeroEquiv 2 E).apply_symm_apply _
  have hv := Hs.embedL2_realPhysical le_rfl v
  rw [he,Hs.physical_zero] at hv
  refine (h.embed_realApply hs v).trans ?_
  rw [hv,operator,ContinuousLinearMap.comp_apply]
  exact congrArg (h.apply (Complexified E)) ((Hs.zeroEquiv 2 _).symm_apply_apply _).symm

theorem inner_embed (u v : L2Class 2 E) :
    inner ℂ (embedL2 u) (embedL2 v) = Complex.ofReal (inner ℝ u v) := by
  rw [L2.inner_def,L2.inner_def,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Sobolev.embedL2_ae u,Sobolev.embedL2_ae v] with x hu hv
  rw [hu,hv,Complexified.inner_embed]

theorem adjoint_real (h : Symbol 0 b) (hs : SymmetricSymbol b) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ContinuousLinearMap.adjoint (h.realOperator hs E) =
      h.conjugated.realOperator (symmetric_conj hs) E := by
  letI := FiniteDimensional.complete ℝ E
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  apply Complex.ofReal_injective
  rw [← inner_embed,← inner_embed,h.conjugated.embed_realOperator,h.embed_realOperator,
    ← h.adjoint,ContinuousLinearMap.adjoint_inner_left]

end Symbol
end Curvature.Sharp
