import Curvature.Regional.Interior.Bounds
import Curvature.Regional.Balance

/-!
# Absorbed balance through the terminal cut

Lemma `st:fd188-2:interior`. The member uses its own signed terminal
development and its own phase family. All restrictions are made after
forming the full slice and face measures. The graph current in
`bel_integral` uses the normal and induced measure of the earlier cap.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η}
    (I : Base W F A)

theorem absorbed (hsmall : 2*M*η ≤ 1/2) (hs : 36 * Regional.bulkConstant (2*M) * η ≤ 1) :
    let E := Regional.energy I.cap.R (I.cap.R.C.metric.jetTensor 0) I.D
    let F₀ := Regional.flux I.cap.B.phases (I.cap.R.C.metric.jetTensor 0) I.D
    0 ≤ I.belRegion.initialEnergy ∧
    IntegrableOn (fun z => I.belRegion.P z (I.belRegion.T₀ z))
      I.belRegion.initial I.belRegion.initialMeasure ∧
    E < ⊤ ∧ F₀ < ⊤ ∧ E.toReal^2 + F₀.toReal^2 ≤ 24 * I.belRegion.initialEnergy := by
  intro E F₀
  obtain ⟨hi,hint⟩ := I.bel_integrable
  obtain ⟨he,hf⟩ := I.bel_finite
  refine ⟨hi,hint,he,hf,?_⟩
  have B := Regional.balance I.cap.reference I.belChart hsmall
  have h := Regional.absorb (Regional.bulkConstant_nonneg I.cap.reference.bounds.constant)
    A.size.1.le hs B.energy_sq B.flux_sq
  dsimp only [E,F₀]
  rw [← I.belChart_D]
  exact h

theorem absorbed_extended (hsmall : 2*M*η ≤ 1/2) (hs : 36 * Regional.bulkConstant (2*M) * η ≤ 1) :
    Regional.energy I.cap.R (I.cap.R.C.metric.jetTensor 0) I.D ^ 2 +
      Regional.flux I.cap.B.phases (I.cap.R.C.metric.jetTensor 0) I.D ^ 2 ≤
        24 * ENNReal.ofReal I.belRegion.initialEnergy := by
  obtain ⟨_,_,he,hf,h⟩ := I.absorbed hsmall hs
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal he.ne,ENNReal.ofReal_toReal hf.ne,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 24),ENNReal.ofReal_ofNat] at hh
  exact hh

end Curvature.Registration.Family.Base
