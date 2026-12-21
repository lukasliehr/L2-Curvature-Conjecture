import Curvature.Fourier.Normalization.Integral
import Curvature.Fourier.Normalization.Weighted
import Curvature.Fourier.Normalization.Gradient
import Curvature.Measure.NormalizedData
import Curvature.Measure.Mollifier

/-!
# Completed Lebesgue classes for angular frequency

Lemma 63.1 (`st:fm085-1:fourier`). Completion does not change
the a.e. filter or the integral of a vector-valued representative.
Transport the actual unitary equivalence to the completed classes
and record its continuous representatives and weighted identity.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Fourier.Normalization
open Sobolev (L2Class Domain pairing kernel weight Hs)

abbrev Full (d : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (volume : Measure (Domain d)).completion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {d : ℕ} {s : ℝ} {f : Domain d → E}

local notation "V₀" => (volume : Measure (Domain d))
local notation "X" => NullMeasurableSpace (Domain d) V₀

/-- The same class, viewed with the completed sigma algebra. -/
def transfer : L2Class d E ≃ₗᵢ[ℂ] Full d E :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ (α := X) (β := Domain d) ℂ id (measurePreserving_from_completion V₀)) (by
      intro u
      have h : MemLp (u : Domain d → E) 2 V₀ := (memLp_completion_iff (μ := V₀)).mp (Lp.memLp u)
      refine ⟨h.toLp _,Lp.ext ?_⟩
      exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_from_completion V₀)).trans
        h.coeFn_toLp)

theorem transfer_apply (u : L2Class d E) :
    (transfer u : Domain d → E) =ᵐ[V₀] u :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_from_completion V₀)

theorem transfer_inverse (u : Full d E) :
    (transfer.symm u : Domain d → E) =ᵐ[V₀] (u : Domain d → E) := by
  have he := (transfer_apply (transfer.symm u)).symm
  rwa [LinearIsometryEquiv.apply_symm_apply] at he

theorem transfer_toLp (hm : MemLp (α := X) f 2 (V₀).completion) :
    transfer.symm (hm.toLp f) = ((memLp_completion_iff (μ := V₀)).mp hm).toLp f :=
  Lp.ext (((transfer_inverse (hm.toLp f)).trans hm.coeFn_toLp).trans
    ((memLp_completion_iff (μ := V₀)).mp hm).coeFn_toLp.symm)

/-- The defining oscillatory integrals agree pointwise. -/
theorem integral_full (ε : ℝ) (f : Domain d → E) (x : Domain d) :
    (2 * π) ^ (-(d:ℝ)/2) • (∫ ξ, kernel (V := Domain d) ε ξ x • f ξ ∂(V₀).completion) =
      representative ε f x := by
  rw [integral_completion_eq]
  rfl

variable [CompleteSpace E]

def completed : Full d E ≃ₗᵢ[ℂ] Full d E :=
  transfer.symm.trans (frequency.trans transfer)

theorem completed_apply (u : Full d E) :
    (completed u : Domain d → E) =ᵐ[V₀] frequency (transfer.symm u) :=
  transfer_apply _

theorem completed_inverse (u : Full d E) :
    (completed.symm u : Domain d → E) =ᵐ[V₀] frequency.symm (transfer.symm u) :=
  transfer_apply _

theorem completed_integrals (hf : Integrable (α := X) f (V₀).completion)
    (hm : MemLp (α := X) f 2 (V₀).completion) :
    Continuous (representative (-1) f) ∧ Continuous (representative 1 f) ∧
    ((completed (hm.toLp f) : Domain d → E) =ᵐ[(V₀).completion] representative (-1) f) ∧
    ((completed.symm (hm.toLp f) : Domain d → E) =ᵐ[(V₀).completion] representative 1 f) := by
  have hi : Integrable f V₀ := (integrable_completion_iff (μ := V₀)).mp hf
  have h := (memLp_completion_iff (μ := V₀)).mp hm
  obtain ⟨h₁,h₂⟩ := forward_integral hi h
  obtain ⟨h₃,h₄⟩ := inverse_integral hi h
  refine ⟨h₁,h₃,(completed_apply _).trans ?_,(completed_inverse _).trans ?_⟩
  · rw [transfer_toLp]
    exact h₂
  · rw [transfer_toLp]
    exact h₄

theorem completed_weighted (s : ℝ) (u : Full d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+(@norm (Domain d) _ ξ)^2)^s) * ‖(completed u : Domain d → E) ξ‖ₑ^2 ∂(V₀).completion) =
      ∫⁻ η, ENNReal.ofReal ((1+4*π^2*‖η‖^2)^s) *
        ‖(𝓕 (transfer.symm u) : L2Class d E) η‖ₑ^2 ∂V₀ := by
  rw [← weighted]
  refine Eq.trans ?_ (lintegral_completion_eq (μ := V₀)
    (f := fun ξ => ENNReal.ofReal ((1+‖ξ‖^2)^s) * ‖frequency (transfer.symm u) ξ‖ₑ^2) ?_)
  · refine lintegral_congr_ae ?_
    exact (completed_apply u).mono fun ξ hξ =>
      congrArg (fun z : E => ENNReal.ofReal ((1+‖ξ‖^2)^s) * ‖z‖ₑ^2) hξ
  · have hh := (Lp.stronglyMeasurable (frequency (transfer.symm u))).enorm
    fun_prop

theorem completed_one (u : Full d E) :
    completed.symm u ∈ Set.range ((transfer (E := E) (d := d)) ∘ (Hs.physical zero_le_one)) ↔
      MemLp (α := X) (fun ξ : Domain d => ‖ξ‖ • (u : Domain d → E) ξ) 2 (V₀).completion := by
  rw [memLp_completion_iff (μ := V₀)]
  have he : (fun ξ => ‖ξ‖ • (transfer.symm u : Domain d → E) ξ) =ᵐ[V₀]
      fun ξ => ‖ξ‖ • (u : Domain d → E) ξ :=
    (transfer_inverse u).mono fun ξ hξ => congrArg (‖ξ‖ • ·) hξ
  rw [← memLp_congr_ae he,← inverse_one]
  exact ⟨fun ⟨v,hv⟩ => ⟨v,transfer.injective hv⟩,fun ⟨v,hv⟩ => ⟨v,congrArg transfer hv⟩⟩

end Curvature.Fourier.Normalization
