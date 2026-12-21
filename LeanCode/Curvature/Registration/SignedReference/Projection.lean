import Curvature.Registration.SignedReference.Controls

/-!
# Projection of the signed budgets

The separate suprema used by `st:fd188-1:unit-atoms` and
`st:fd188-1:strip` are bounded before combining them. No
representative of a time equivalence class is used at the caps.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitSlab.SignedBounds

variable {terminal : Bool} {R : UnitSlab terminal}
    {M η : ℝ} {ph : Fin 2 → UnitPhase R} (h : R.SignedBounds ph M η)

include h

theorem low_le : (⨆ s, R.low s) ≤ ENNReal.ofReal (M * η) :=
  (le_add_right (le_add_left le_rfl)).trans h.low

theorem lapse_le : R.lapseError + R.lapseGradient ≤ ENNReal.ofReal (M * η) :=
  (le_add_right (le_add_right le_rfl)).trans h.low

theorem lapseGradient_le : R.lapseGradient ≤ ENNReal.ofReal (M * η) :=
  (le_add_left le_rfl).trans h.lapse_le

theorem curvature_le :
    (⨆ s, R.curvatureSize s) + (⨆ i, (ph i).flux) ≤ ENNReal.ofReal (M * η) := by
  refine le_trans ?_ h.low
  exact add_le_add (le_add_left (iSup_mono fun s => le_add_left le_rfl)) le_rfl

theorem kH1_le : (⨆ s, R.kH1 s) ≤ ENNReal.ofReal (M * η) := by
  refine le_trans ?_ h.low_le
  exact iSup_mono fun s => le_add_right (le_add_right (le_add_left le_rfl))

theorem dkSize_le : (⨆ s, R.dkSize s) ≤ ENNReal.ofReal (M * η) := by
  refine le_trans ?_ h.low_le
  exact iSup_mono fun s => le_add_right (le_add_left le_rfl)

theorem kSize_six : (⨆ s, R.kSize s 6) ≤ ENNReal.ofReal (M * η) := by
  refine le_trans ?_ h.slice
  apply iSup_mono
  intro s
  unfold sliceBudget
  iterate 10 apply le_add_right
  exact le_add_left (le_add_left le_rfl)

end Curvature.Registration.UnitSlab.SignedBounds
