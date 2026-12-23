import Curvature.Aggregation.AssembledError.Extend

/-!
# The annular operators are unique

For `st:a20-physical-error:estimate` and `st:zp-s180:errors`. On a birth cut `[s,S]` the classical
outputs `R_σ f = □ S_σ f` and `(R_σ f,d R_σ f)` of the annular classes f belong to the output spaces
of an error record. They determine one map each on the space of all annular classes, whatever
annulus is chosen for f. Both maps are complex linear.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Aggregation.AssembledError

open Angular (Space)
open Optical.NormalData (Sign)

variable {S : ℝ}

/-- The classical annular operators are unique on every birth cut `[s,S]` and for both signs. There
is exactly one map from the annular classes to `L²(dV)` with the values `R_σ f`, and exactly one to
the pairs of scalars and covectors with the values `(R_σ f,d R_σ f)`. Both are complex linear. -/
def PhaseProduct.UniqueOperators (P : PhaseProduct S) : Prop := ∀ s ∈ Icc 0 S, ∀ σ : Sign,
  (∃ R : annularData →ₗ[ℂ] Lp ℂ 2 (P.cut s),
    (∀ f, R f =ᵐ[P.cut s] P.error σ (f.val : Space → ℂ)) ∧
      ∀ R' : annularData → Lp ℂ 2 (P.cut s),
        (∀ f, R' f =ᵐ[P.cut s] P.error σ (f.val : Space → ℂ)) → R' = R) ∧
  ∃ R : annularData →ₗ[ℂ] PairSpace P s,
    (∀ f, (R f).fst =ᵐ[P.cut s] P.error σ (f.val : Space → ℂ) ∧
      (R f).snd.field =ᵐ[P.cut s] P.errorDiff σ (f.val : Space → ℂ)) ∧
      ∀ R' : annularData → PairSpace P s,
        (∀ f, (R' f).fst =ᵐ[P.cut s] P.error σ (f.val : Space → ℂ) ∧
          (R' f).snd.field =ᵐ[P.cut s] P.errorDiff σ (f.val : Space → ℂ)) → R' = R

/-- An error record contains the unique classical annular operators. -/
theorem ErrorRecord.unique_operators {P : PhaseProduct S} {K η : ℝ} (h : ErrorRecord P K η) :
    P.UniqueOperators := by
  intro s hs σ
  refine ⟨⟨h.scalarCore hs σ,h.scalarCore_ae hs σ,fun R' h' => funext fun f => ?_⟩,
    h.pairCore hs σ,fun f => ?_,fun R' h' => funext fun f => ?_⟩
  · exact Lp.ext ((h' f).trans (h.scalarCore_ae hs σ f).symm)
  · obtain ⟨h₁,h₂⟩ := h.pairCore_apply hs σ f
    rw [h₁,h₂]
    exact ⟨h.scalarCore_ae hs σ f,h.covectorCore_ae hs σ f⟩
  · obtain ⟨h₁,h₂⟩ := h.pairCore_apply hs σ f
    have h₃ : (R' f).fst = (h.pairCore hs σ f).fst := by
      rw [h₁]
      exact Lp.ext ((h' f).1.trans (h.scalarCore_ae hs σ f).symm)
    have h₄ : (R' f).snd = (h.pairCore hs σ f).snd := by
      rw [h₂]
      exact CovectorL2.ext ((h' f).2.trans (h.covectorCore_ae hs σ f).symm)
    exact (WithLp.equiv 1 _).injective (Prod.ext h₃ h₄)

end Curvature.Aggregation.AssembledError
