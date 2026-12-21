import Curvature.Extension.SelectedData

/-!
# The reference threshold

Part 19, `st:reference-Rendall:setting`. The bound on the input is
strict. The fixed minimum supplies both conditions for small selected
data, and the same fields realize every order of the extension theorem.
-/

open Set
open scoped ENNReal
noncomputable section

namespace Curvature.Extension.Classical

open Boundary Low Residual Final
open scoped Curvature.Extension.Radial.RightInverse
attribute [local instance] inputSpace correctionReal pairReal sourceReal paramSpace
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 600000

variable {c : Choices}

structure ReferenceData (S : Setup c) where
  input : Data
  strict : input.δ < ENNReal.ofReal S.δ_star

namespace ReferenceData

variable {S : Setup c} (D : ReferenceData S)

def selected : SelectedData S where
  input := D.input
  small := D.strict.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  margin := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top D.strict.le
    rw [ENNReal.toReal_ofReal S.δ_star_range.1.le] at hh
    exact dataThreshold_margin S.C_low_ge hh

abbrev fields := D.selected.fields
abbrev g := D.fields.g
abbrev k := D.fields.k

theorem conclusion : Conclusion D.fields (extensionConstant S.C_low) S.Ctame S.Cann := by
  obtain ⟨w,hw,_⟩ := S.conclusion D.input D.strict
  exact (Subsingleton.elim w D.fields) ▸ hw

theorem agreement : EqOn D.g D.input.g (Metric.closedBall 0 1) ∧
    EqOn D.k D.input.k (Metric.closedBall 0 1) := ⟨D.fields.agree_g.1,D.fields.agree_k.1⟩

end ReferenceData
end Curvature.Extension.Classical
