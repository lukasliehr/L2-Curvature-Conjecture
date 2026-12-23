import Curvature.Aggregation.PrefixData.Individual
import Curvature.Aggregation.PrefixHeat.SignedCharts

/-!
# The signed prefixes of a selected prefix

For Lemma `st:fd147-3:cut-heat`, step 1. A selected prefix, transported graph charts of `v_-` with
comparison K, the bound `|b-1| ≤ κ/2` and `0 < η ≤ κ = 1/64` give for every cap system and both
branches a signed prefix with the original cap, the same product and the section charts `(v,y)`.
Conversely the phase fields, faces and charts of every signed prefix formed from the selected prefix
are those of `u_-` in the transported graph at the level `-v`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

universe u

namespace Curvature.Aggregation.PrefixData.Base

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open NormalRecord (Multipliers)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event Sign minus)
open Strategy.Provisional

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {C : BaseChoices p} {μ : Multipliers C.low} {ε : ℝ} (X : Base.{u} C μ ε)

/-- The fields of both increasing branches at a point of the closed slab are those of `u_-`. -/
theorem branch_fields (σ : Sign) {q : Event} (hq : q.1 ∈ Icc 0 X.S) (θ : Sphere) :
    (increasing X.T σ).b q θ = X.phase.b q θ ∧
    PhaseSlab.normal (increasing X.T σ) q θ = PhaseSlab.normal X.phase q θ ∧
    (increasing X.T σ).L q θ = X.phase.L q θ ∧ (increasing X.T σ).B q θ = X.phase.B q θ ∧
    (increasing X.T σ).jet q θ = X.phase.jet q θ := by
  have h (q : Event) (hq : q.1 ∈ Icc 0 X.S) :
      (increasing X.T σ).phase θ q = X.phase.phase θ q :=
    (X.increasing_eq σ hq θ).trans (X.frame_fields hq θ).1.1.symm
  obtain ⟨-,h₁,h₂,h₃,h₄⟩ := agree_fields (P := increasing X.T σ) (Q := X.phase) h hq
  exact ⟨h₁,congrArg Prod.snd h₂,h₃,h₄,
    agree_jet (P := increasing X.T σ) (Q := X.phase) h hq⟩

variable {Λ K : ℝ} {h : UniformDatum X.T Λ} (L : LabelCharts h)

/-- The signed prefix of a selected prefix on the branch σ. It keeps the unsigned cap with its sign,
the slab with its ordered phases and the size `η`. -/
def signedPrefix (hK : 2 ≤ K) (H : ∀ θ, (L.graphChart minus θ).Comparison K)
    (hη : X.record.q.η ∈ Ioc (0:ℝ) (1/64))
    (hb : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, |X.defect q θ| ≤ 1/64/2)
    {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign) :
    SignedPrefix (C.signedChoices (one_le_two.trans hK) κ) X.S X.record.q.η where
  q := X.record.datum.s
  cap := X.record.datum.D
  threshold := X.record.capSize_le.2.1.trans (min_le_right _ _)
  datum := X.T
  lapse := X.uniform.lapse
  initial := X.record.datum.cap_values
  compared := X.slab_compared hK
  branch := σ
  charts := X.signedCharts L H σ
  near q hq θ := by
    rw [(X.branch_fields σ hq θ).1]
    exact hb q hq θ
  size := hη
  system := s

/-- The signed prefix has the data of the selected prefix and the transported graphs of L. -/
theorem signedPrefix_isSigned (hL : L.plane = X.plane) (hK : 2 ≤ K)
    (H : ∀ θ, (L.graphChart minus θ).Comparison K) (hη : X.record.q.η ∈ Ioc (0:ℝ) (1/64))
    (hb : ∀ q : Event, q.1 ∈ Icc 0 X.S → ∀ θ, |X.defect q θ| ≤ 1/64/2)
    {κ : CapConstants} (s : ∀ j, CapSystem κ j) (σ : Sign) :
    X.IsSigned L (one_le_two.trans hK) s σ (X.signedPrefix L hK H hη hb s σ) where
  sign := rfl
  cap := rfl
  datum := rfl
  branch := rfl
  basis θ := by
    change L.plane minus θ = _
    rw [hL]
  graph _ _ _ _ := rfl
  system := rfl

end Curvature.Aggregation.PrefixData.Base
