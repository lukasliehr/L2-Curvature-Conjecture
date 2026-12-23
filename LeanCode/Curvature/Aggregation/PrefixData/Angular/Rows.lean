import Curvature.Aggregation.PrefixData.Angular.Chords
import Curvature.Aggregation.PrefixData.Magnitudes

/-!
# The bounds of a selected prefix before the angular records

For `st:fd147-3:rays`. The optical charts and the coefficient magnitudes give, with one number after
the parameters of `D₀` and before the threshold, the chords of the normals, the pointwise bounds of
`τ`, `b - 1` and `d_ω b`, the own face norms of the nine coefficients for all exponents between two
and six, the five lapse and coefficient norms, and the sum of the pointwise ray suprema of the norms
of `χ, d, κ̄, ζ` in `L²(dt)` on every face.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive (angularD)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical
open Optical.NormalData (Event Sign plus minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The bounds of a datum of `D₀` with the number H, without the angular records. -/
structure PrefixRows {C : DomainChoices p} (H : ℝ) {μ : Multipliers C.low} {ε : ℝ}
    (X : Base.{u} C.toBaseChoices μ ε) (D : Domain C X) : Prop where
  chord : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ ν : Sphere,
    let r := X.T.slab.length q (PhaseSlab.normal X.phase q θ - PhaseSlab.normal X.phase q ν)
    1/2 * ‖(θ : Space) - ν‖ ≤ r ∧ r ≤ 2 * ‖(θ : Space) - ν‖
  scalars : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ,
    |PhaseSlab.tau X.phase q θ| + |X.defect q θ| ≤ H * X.record.q.η
  slope : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, ‖angularD (X.phase.b q) θ‖ ≤ H * X.record.q.η
  own : ∀ (i : Fin 9) (q : ℝ≥0∞), 2 ≤ q → q ≤ 6 →
    ownNorm X.T univ q (fun p θ => coefficientLength X.phase θ i p) ≤
      ENNReal.ofReal (H * X.record.q.η)
  coefficients : coefficientSum X.T ≤ ENNReal.ofReal (H * X.record.q.η)
  /-- The four pointwise suprema over the rays of a face. -/
  row : ∀ (θ : Sphere) (v : ℝ), rayRow X.T minus θ v X.S ≤ ENNReal.ofReal (H * X.record.q.η)
  /-- The sum of the four norms on one ray. -/
  rays : ∀ {θ : Sphere} {v : ℝ} {γ : ℝ → Space}, IsRay X.T minus θ v γ →
    raySum X.T minus θ X.S γ ≤ ENNReal.ofReal (H * X.record.q.η)

/-- The bounds hold for sufficiently small data of `D₀`. The number H and the threshold follow the
parameters of `D₀` and precede the multipliers and the product. -/
theorem exists_prefixRows (C : DomainChoices p) : ∃ H : ℝ, 1 ≤ H ∧
    C.Small fun {_ _} (X : Base.{u} C.toBaseChoices _ _) D => PrefixRows H X D := by
  obtain ⟨εA,CA,hA⟩ :=
    Strategy.Provisional.exists_angularWitness C.low.choices.toPreparation
  obtain ⟨q,-⟩ := Heat.Profiles.exists_order 2 le_rfl
  obtain ⟨k,Kg,-,-,-,-,-,η₁,h₁,hE⟩ := optical_charts.{u} C hA q
  obtain ⟨Km,hm,hM⟩ := exists_magnitudes.{u} C.toBaseChoices k.ordinary
  have h₂ := C.one_le_Cbr
  have h₃ := (C.opticalCost_bounds CA).2.1
  refine ⟨128 * C.opticalCost CA + Km,by linarith,η₁,h₁,?_⟩
  intro μ ε X D hX
  have E := hE X D hX
  have hη : 0 ≤ X.record.q.η := (Domain.size_mem (X := X)).1.le
  have hw {x : ℝ} (hx : x ≤ 128 * C.opticalCost CA + Km) :
      x * X.record.q.η ≤ (128 * C.opticalCost CA + Km) * X.record.q.η :=
    mul_le_mul_of_nonneg_right hx hη
  have H := hM X E.inputs.comparison (fun θ => (E.comparison minus θ).1) E.inputs.ordinary
  exact {
    chord := fun q hq θ ν => E.chords_two hq θ ν
    scalars := fun q hq θ => (D.minus_scalars hq θ).trans (hw (by linarith))
    slope := fun q hq θ => by
      have h := E.charts.pointwise minus q hq θ
      have h₄ := abs_nonneg (X.T.b minus q θ - 1)
      have h₅ := norm_nonneg (angularGram X.T minus q θ - innerSL ℝ)
      have hb : X.phase.b q = X.T.b minus q := funext fun ν => X.T.phase_b hq
      rw [hb]
      refine le_trans (by linarith) (hw (by linarith : 128 * C.opticalCost CA ≤ _))
    own := fun i q hq hq' => (H.1 i q hq hq').trans (ENNReal.ofReal_le_ofReal (hw (by linarith)))
    coefficients := H.2.2.trans (ENNReal.ofReal_le_ofReal (hw (by linarith)))
    row := fun θ v => (E.row minus θ v).trans (ENNReal.ofReal_le_ofReal (hw (by linarith)))
    rays := fun hγ => (E.rays hγ).trans (ENNReal.ofReal_le_ofReal (hw (by linarith))) }

end Curvature.Aggregation.PrefixData
