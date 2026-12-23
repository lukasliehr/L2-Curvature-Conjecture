import Curvature.Aggregation.PrefixData.Domain
import Curvature.Strategy.FaceRecords.Inputs
import Curvature.Strategy.Provisional.Sharp

/-!
# Broad rows and cap tests of the conditional domain

First part of `st:fd147-3:optical`. The two terminal rows of `D₀` give the three broad rows on every
face, since essential suprema are at most pointwise ones and the third row consists of the three
bulk terms of `E(χ)`. With witnesses `ε_A,C_A'` of the angular cap bounds the size is `h = C_b η`
with `C_b = max(1,C_br,C_A')`. The ray sums and the angular defects of the cap are at most h.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixData

open Angular (Space Sphere)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical.NormalData (Event Sign)
open Strategy.Provisional

section Rows
variable {S : ℝ} (T : TransportedDatum S) (r : ℝ)

/-- The third row is a part of the energy of `χ`, hence of the second row. -/
theorem shearRow_le (σ : Sign) (θ : Sphere) (c : ℝ) :
    shearRow T σ θ c r ≤ energyRow T σ θ c r ∧ shearRow T σ θ c r ≤ supremumRow T σ θ c r := by
  have h : shearRow T σ θ c r ≤ faceEnergy T σ θ c r (chiField T σ θ) :=
    le_self_add.trans le_self_add
  exact ⟨h.trans ((le_self_add.trans le_self_add).trans le_self_add),
    h.trans ((le_self_add.trans le_self_add).trans le_self_add)⟩

/-- `X₃(r) ≤ X₂(r)`. -/
theorem runningRow_third : runningRow T 2 r ≤ runningRow T 1 r :=
  iSup_mono fun σ => iSup_mono fun θ => iSup_mono fun c => (shearRow_le T r σ θ c).2

variable {T r}

/-- One face in the running row. -/
theorem le_runningRow (i : Fin 3) (σ : Sign) (θ : Sphere) (c : ℝ) :
    ![rayRow T σ θ c r,supremumRow T σ θ c r,shearRow T σ θ c r] i ≤ runningRow T i r :=
  le_iSup_of_le σ (le_iSup_of_le θ (le_iSup_of_le c le_rfl))

end Rows

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : DomainChoices p} {μ : Multipliers C.low} {ε : ℝ} {X : Base.{u} C.toBaseChoices μ ε}

/-- The constant `C_b = max(1,C_br,C_A')`. -/
def DomainChoices.opticalCost (C : DomainChoices p) (CA : ℝ) : ℝ := max 1 (max C.Cbr CA)

theorem DomainChoices.opticalCost_bounds (C : DomainChoices p) (CA : ℝ) :
    1 ≤ C.opticalCost CA ∧ C.Cbr ≤ C.opticalCost CA ∧ CA ≤ C.opticalCost CA ∧
      max C.Cbr (max 1 CA) = C.opticalCost CA :=
  ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),max_left_comm _ _ _⟩

namespace Domain

variable (D : Domain C X)

theorem size_mem : X.record.q.η ∈ Ioc (0:ℝ) 1 :=
  (X.record.q.sizes X.record.unit).η_mem.1 |> fun h => ⟨h,(X.record.q.sizes X.record.unit).unit⟩

include D

/-- The three terminal rows are at most `C_br η`. -/
theorem rows (i : Fin 3) :
    runningRow X.T i X.S ≤ ENNReal.ofReal (C.Cbr * X.record.q.η) := by
  fin_cases i
  · exact D.first
  · exact D.second
  · exact (runningRow_third X.T X.S).trans D.second

/-- The three broad rows at `C_br η` on every face of both signs. -/
theorem broadRows : BroadRows D.provisional.inputs (C.Cbr * X.record.q.η) where
  rays σ θ v := (le_runningRow (T := X.T) 0 σ θ v).trans D.first
  energies σ θ v := by
    have h := (D.labels.graphChart σ θ).supremumRow_eq (c := v) X.T.pos le_rfl
    exact h.symm.trans_le ((le_runningRow (T := X.T) 1 σ θ v).trans D.second)
  shear σ θ v := ((le_runningRow (T := X.T) 2 σ θ v).trans (runningRow_third X.T X.S)).trans
    D.second

/-- On every ray of both signs the sum of the four norms in `L²(dt)` is at most `C_b η`. -/
theorem ray_tests (CA : ℝ) {σ : Sign} {θ : Sphere} {v : ℝ} {γ : ℝ → Space}
    (hγ : IsRay X.T σ θ v γ) :
    raySum X.T σ θ X.S γ ≤ ENNReal.ofReal (C.opticalCost CA * X.record.q.η) :=
  (raySum_le hγ X.S).trans ((D.broadRows.rays σ θ v).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (C.opticalCost_bounds CA).2.1 size_mem.1.le)))

/-- The logarithmic terms and the error of the Gram form at time zero have sum at most `C_b η` for
both signs, if `η ≤ ε_A`. -/
theorem cap_tests {εA CA : ℝ} (hA : AngularWitness C.low.choices.toPreparation εA CA)
    (hη : X.record.q.η ≤ εA) (σ : Sign) (θ : Sphere) (x : Space) :
    |Real.log (X.T.b σ (0,x) θ)| + ‖angularD (fun ν => Real.log (X.T.b σ (0,x) ν)) θ‖ +
      ‖angularGram X.T σ (0,x) θ - innerSL ℝ‖ ≤ C.opticalCost CA * X.record.q.η := by
  have ha : X.record.datum.input.d.η.toReal ≤ X.record.q.η := D.provisional.inputs.input
  refine (D.provisional.inputs.capValues.angular (hA.bound X.record.datum.input
    X.record.datum.threshold (ha.trans hη) σ) θ x).trans ?_
  exact mul_le_mul (C.opticalCost_bounds CA).2.2.1 ha ENNReal.toReal_nonneg
    (zero_le_one.trans (C.opticalCost_bounds CA).1)

end Domain

end Curvature.Aggregation.PrefixData
