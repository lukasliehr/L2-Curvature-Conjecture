import Curvature.Aggregation.PrefixOptics.Charts

/-!
# The chords of the normals of a selected prefix

For `st:fd147-3:rays` and `st:fd147-3:separation`. The angular charts at the size `C_b η` compare
the distances of the normals `N_ω` of `u_-` in the slice metric with those of the angles, with the
factors `1 ± 128C_b η`, on the closed slab and the whole sphere. These factors are in `[1/2,2]`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.NormalData (Event plus minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : DomainChoices p} {CA : ℝ} {k : RecordConstants} {Kf : ℝ} {μ : Multipliers C.low} {ε : ℝ}
    {X : Base.{u} C.toBaseChoices μ ε} {D : Domain C X}

/-- The unit normal of `u_-` is the vector `V_-` of the transported datum. -/
theorem Base.normal_eq {C : BaseChoices p} {μ : Multipliers C.low} (X : Base.{u} C μ ε) {q : Event}
    (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) : PhaseSlab.normal X.phase q θ = X.T.V minus q θ :=
  congrArg Prod.snd (X.T.phase_N (σ := minus) (θ := θ) (p := q) hq)

/-- The normals have unit length. -/
theorem Base.normal_unit {C : BaseChoices p} {μ : Multipliers C.low} (X : Base.{u} C μ ε)
    {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    X.T.slab.slice q (PhaseSlab.normal X.phase q θ) (PhaseSlab.normal X.phase q θ) = 1 :=
  PhaseSlab.normal_unit X.phase hq (mem_univ θ)

/-- The chord comparison with the factors `1 ± 128C_b η`. -/
theorem OpticalEstimates.chords (E : OpticalEstimates C CA k Kf X D) {q : Event}
    (hq : q.1 ∈ Icc 0 X.S) (θ ν : Sphere) :
    let r := X.T.slab.length q (PhaseSlab.normal X.phase q θ - PhaseSlab.normal X.phase q ν)
    let h := 128 * (C.opticalCost CA * X.record.q.η)
    (1 - h) * ‖(θ : Space) - ν‖ ≤ r ∧ r ≤ (1 + h) * ‖(θ : Space) - ν‖ := by
  have h₁ := (E.charts.full.charts minus).chords q ⟨hq,mem_univ _⟩ θ ν
  have hl (v : Space) : D.uniform.product.length q v = X.T.slab.length q v :=
    congrFun ((D.uniform.buffer plus).product_length q) v
  rw [hl,D.uniform.product_V hq,D.uniform.product_V hq] at h₁
  intro r h
  simp only [r,h]
  rw [X.normal_eq hq,X.normal_eq hq]
  exact h₁

/-- The chord comparison with the factors `1/2` and `2`. -/
theorem OpticalEstimates.chords_two (E : OpticalEstimates C CA k Kf X D) {q : Event}
    (hq : q.1 ∈ Icc 0 X.S) (θ ν : Sphere) :
    let r := X.T.slab.length q (PhaseSlab.normal X.phase q θ - PhaseSlab.normal X.phase q ν)
    1/2 * ‖(θ : Space) - ν‖ ≤ r ∧ r ≤ 2 * ‖(θ : Space) - ν‖ := by
  obtain ⟨h₁,h₂⟩ := E.chords hq θ ν
  have h₃ := E.size.1
  have h₄ := norm_nonneg ((θ : Space) - ν)
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) h₄) h₁,
    h₂.trans (mul_le_mul_of_nonneg_right (by linarith) h₄)⟩

end Curvature.Aggregation.PrefixData
