import Curvature.Fourier.Normalization.Completion

/-!
# Unitary angular frequency on both Lebesgue spaces

Lemma 63.1 (`st:fm085-1:fourier`). The Borel and completed
constructions have the same pointwise integral representatives and
the same physical Hˢ classes. In particular compact weak tests use
the same Bochner integral for the two choices of sigma algebra.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal InnerProductSpace Topology Real Distributions
noncomputable section

namespace Curvature.Fourier.Normalization
open Sobolev (L2Class Domain pairing kernel weight Hs HasWeakDeriv axis testD)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : ℕ} {s : ℝ}

local notation "V₀" => (volume : Measure (Domain d))

theorem completed_weighted_finite (hs : 0 ≤ s) (u : Full d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+(@norm (Domain d) _ ξ)^2)^s) *
      ‖(completed u : Domain d → E) ξ‖ₑ^2 ∂(V₀).completion) < ⊤ ↔
      transfer.symm u ∈ Set.range (Hs.physical hs) := by
  rw [completed_weighted,← weighted,weighted_finite hs]

theorem completed_weighted_norm (hs : 0 ≤ s) (u : Hs s d E) :
    (∫⁻ ξ, ENNReal.ofReal ((1+(@norm (Domain d) _ ξ)^2)^s) *
      ‖(completed (transfer (Hs.physical hs u)) : Domain d → E) ξ‖ₑ^2 ∂(V₀).completion) =
      ‖u‖ₑ ^ 2 := by
  rw [completed_weighted,LinearIsometryEquiv.symm_apply_apply,← weighted,weighted_norm hs]

omit [CompleteSpace E] in
theorem test_transfer (φ : Domain d → ℝ) (u : Full d E) :
    (∫ x, φ x • (u : Domain d → E) x ∂(V₀).completion) =
      ∫ x, φ x • transfer.symm u x ∂V₀ := by
  rw [integral_completion_eq]
  exact integral_congr_ae ((transfer_inverse u).symm.mono fun x hx => congrArg (φ x • ·) hx)

/-- Since both classes are L², local integrability is automatic.
The displayed compact-test equation uses completed Lebesgue measure. -/
theorem completed_partial (i : Fin d) (u v : Full d E) :
    (∀ φ : 𝓓((⊤ : TopologicalSpace.Opens (Domain d)),ℝ),
      (∫ x, φ x • (v : Domain d → E) x ∂(V₀).completion) =
        ((-1:ℝ) ^ [axis i].length) •
          ∫ x, testD [axis i] φ x • (u : Domain d → E) x ∂(V₀).completion) ↔
      (completed v : Domain d → E) =ᵐ[(V₀).completion] (fun ξ : Domain d =>
        (Complex.I * (ξ i : ℂ)) • (completed u : Domain d → E) ξ) := by
  have he : (fun ξ : Domain d => (Complex.I * (ξ i : ℂ)) • (completed u : Domain d → E) ξ)
      =ᵐ[V₀] fun ξ => (Complex.I * (ξ i : ℂ)) • frequency (transfer.symm u) ξ :=
    (completed_apply u).mono fun ξ hξ => congrArg ((Complex.I * (ξ i : ℂ)) • ·) hξ
  simp_rw [test_transfer]
  rw [Measure.ae_completion]
  constructor
  · intro hd
    have hh : HasWeakDeriv volume ⊤ [axis i] (transfer.symm u : L2Class d E)
        (transfer.symm v : L2Class d E) :=
      ⟨((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,
        ((Lp.memLp _).locallyIntegrable (by norm_num)).locallyIntegrableOn _,hd⟩
    exact (completed_apply v).trans ((frequency_partial i hh).trans he.symm)
  · intro h
    exact ((frequency_partial_iff i (transfer.symm u) (transfer.symm v)).mpr
      ((completed_apply v).symm.trans (h.trans he))).equation

end Curvature.Fourier.Normalization
