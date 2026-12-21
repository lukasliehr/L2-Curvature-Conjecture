import Curvature.Parabolic.Continuation.Sobolev.Evaluation
import Curvature.Parabolic.Pointwise

/-!
# Classical and Fourier graph regularity

Lemma 21.6(b) (`st:paracont-b:sobolev-identification`). The path
family is defined on the original closed interval. We pull the
jet estimates back by a linear map, so both endpoint jets are
retained even though the family was clamped outside the interval.
-/

open Filter MeasureTheory Set
open scoped ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation

open Graph (Plane Label strip)
open Sobolev (Domain MultiIndex)

namespace Path

variable {a b : ℝ} (p : Path (Icc a b)) (hab : a < b)

private def inclusion : Label →L[ℝ] Pointwise.Point (Domain 0) :=
  ContinuousLinearMap.inr ℝ (Domain 0) Label

private theorem maps (a b : ℝ) :
    MapsTo inclusion (strip (Icc a b)) (Pointwise.strip a b univ) :=
  fun _ hw => ⟨mem_univ _,hw⟩

private theorem preimage (a b : ℝ) :
    inclusion ⁻¹' Pointwise.strip a b univ = strip (Icc a b) :=
  Set.ext fun _ => ⟨fun h => h.2,fun h => maps a b h⟩

private theorem eq_family :
    EqOn p.remainder ((p.family hab).value ∘ inclusion) (strip (Icc a b)) :=
  fun _ hw => (p.family_value hab hw).symm

include hab

theorem joint : ContDiffOn ℝ ∞ p.remainder (strip (Icc a b)) :=
  ((p.family hab).joint.comp inclusion.contDiff.contDiffOn (maps a b)).congr (p.eq_family hab)

theorem bounded (n : ℕ) (v : Fin n → Label) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ strip (Icc a b),
      ‖iteratedFDerivWithin ℝ n p.remainder (strip (Icc a b)) z v‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := (p.family hab).bounded (isCompact_singleton (x := (0 : Domain 0)))
    (subset_univ _) n (fun i => inclusion (v i))
  refine ⟨B,hB,fun z hz => ?_⟩
  have hu : UniqueDiffOn ℝ (inclusion ⁻¹' Pointwise.strip a b univ) := by
    rw [preimage]
    exact (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have he := inclusion.iteratedFDerivWithin_comp_right (p.family hab).joint
    (p.family hab).unique hu (maps a b hz)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  rw [preimage] at he
  rw [iteratedFDerivWithin_congr (p.eq_family hab) hz,he]
  exact h (0,z) ⟨rfl,hz⟩

theorem mixed {d : ℕ} (e : Fin d → Label) (α : MultiIndex d) :
    ContinuousOn (Mixed.derivsWithin e α p.remainder (strip (Icc a b))) (strip (Icc a b)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ strip (Icc a b),
      ‖Mixed.derivsWithin e α p.remainder (strip (Icc a b)) z‖ ≤ B :=
  ⟨Mixed.continuousOn_derivsWithin _ _ ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ)
    (p.joint hab),p.bounded hab _ ((Mixed.word α).map e).get⟩

end Path
end Curvature.Parabolic.Continuation
