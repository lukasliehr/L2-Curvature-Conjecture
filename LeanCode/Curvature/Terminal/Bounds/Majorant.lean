import Curvature.Registration.NormalizedInput
import Curvature.Introduction.Size

/-!
# The intrinsic majorants of the joined pair

Definition `terminal:bounds`. Use the positive-sign member's initial
data to evaluate the intrinsic sums of the rescaled joined pair.
The sign in the actual reversed terminal development is thereby
kept separate from the sign of the initial second form. The domain
is indexed by the joined fields themselves.
-/

open Filter MeasureTheory Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal

open Harmonic (X)
open Registration (NormalizedInput SignedWitness JoinedPair Eligible joined)
open Extension.Classical (Choices Setup ReferenceData)

variable {c : Choices} {s : Setup c} {cStar Cext M η : ℝ}

abbrev Domain (s : Setup c) (cStar η : ℝ) := {z : JoinedPair // Eligible s cStar η z}

namespace Domain
variable (z : Domain s cStar η)

def selected : ReferenceData s := z.property.1.choose

theorem joined_selected : joined (selected z) = z.val := z.property.1.choose_spec

theorem selected_size : (joined (selected z)).size ≤ ENNReal.ofReal (cStar * η) := by
  rw [joined_selected]
  exact z.property.2

end Domain

variable (A : NormalizedInput s cStar Cext M η) (z : Domain s cStar η)

abbrev terminal := (A.assign z).minus

include A in
theorem sharp_valid : Registration.Sharp.Valid (Domain.selected z) false := by
  obtain ⟨h,_⟩ := (A.valid (Domain.selected z) (Domain.selected_size z)).1.record
  exact h

def sharpData := (sharp_valid A z).datum

/-- The initial labels of the assigned terminal member realize exactly
the two fields used to evaluate the intrinsic sums. -/
theorem terminal_valid : (terminal A z).For (Domain.selected z) := by
  have he : A.toSignedReference.pair (Domain.selected z) (Domain.selected_size z) = A.assign z :=
    congrArg A.assign (Subtype.ext (Domain.joined_selected z))
  have hh := (A.toSignedReference.pair_valid (Domain.selected z) (Domain.selected_size z)).2
  rw [he] at hh
  exact hh

theorem terminal_cap :
    let R := (terminal A z).R
    let s₀ := Registration.UnitTime.zero true
    inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) R.ι (R.γ s₀) = (sharpData A z).g ∧
      inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) R.ι (R.k s₀) = (sharpData A z).k :=
  ⟨(terminal_valid A z).cap.metric,(terminal_valid A z).cap.second⟩

theorem sharp_fields (x : X) :
    (sharpData A z).g x = Extension.Classical.Final.metricField z.val.1 ((4:ℝ) • x) ∧
    (sharpData A z).k x = (4:ℝ) • Extension.Classical.Final.metricField z.val.2 ((4:ℝ) • x) := by
  have he := Domain.joined_selected z
  change Extension.Classical.Final.metricField (Domain.selected z).g ((4:ℝ) • x) = _ ∧
    (4:ℝ) • Extension.Classical.Final.metricField (Domain.selected z).k ((4:ℝ) • x) = _
  rw [show (Domain.selected z).g = z.val.1 from congrArg Prod.fst he,
    show (Domain.selected z).k = z.val.2 from congrArg Prod.snd he]
  exact ⟨rfl,rfl⟩

def majorant (j : ℕ) : ℝ≥0∞ :=
  if j = 0 then ENNReal.ofReal η else ENNReal.ofReal η + (sharpData A z).P j

theorem majorant_zero : majorant A z 0 = ENNReal.ofReal η := rfl

theorem majorant_positive {j : ℕ} (hj : 0 < j) :
    majorant A z j = ENNReal.ofReal η + (sharpData A z).P j :=
  if_neg hj.ne'

theorem majorant_lower (j : ℕ) : ENNReal.ofReal η ≤ majorant A z j := by
  unfold majorant
  split
  · exact le_rfl
  · exact le_self_add

theorem majorant_mono : Monotone (majorant A z) := by
  intro i j hij
  rcases Nat.eq_zero_or_pos i with hi|hi
  · rw [hi,majorant_zero]
    exact majorant_lower A z j
  rw [majorant_positive A z hi,majorant_positive A z (hi.trans_le hij)]
  exact add_le_add le_rfl ((sharpData A z).P_mono hij)

end Curvature.Terminal
