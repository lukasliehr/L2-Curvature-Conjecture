import Curvature.Registration.ReferenceSlab.Estimates
import Curvature.Registration.SignedReference.Controls
import Curvature.Registration.SignedReference.Development

/-!
# The bounds of an exported slab

For `st:fd180-6:geometry`. The structure contains the fields (R1), (R2) and (R3) of
`st:global-maximal:reference` at `(C,η)`, the comparison two of the leaf metrics in the labels, the
range `[1/2,1]` of the lapse and the bound of `‖∇²n‖₂ + ‖Ric‖₂` on every leaf. The Cartan remainder
of (R4) is not part of it. The sum of all low norms costs `4Cη`.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section

namespace Curvature.Registration.UnitSlab

variable {terminal : Bool} (R : UnitSlab terminal)

/-- The bounds of `st:fd180-6:geometry` for a unit slab with two phases. -/
structure GeometryBounds (ph : Fin 2 → UnitPhase R) (C η : ℝ) : Prop where
  constant : 2 ≤ C
  size : η ∈ Ioc (0:ℝ) 1
  curvature : (⨆ s, R.curvatureSize s) + (⨆ i, (ph i).flux) ≤ ENNReal.ofReal (C * η)
  second : (⨆ s, R.kH1 s) + (⨆ s, R.dkSize s) ≤ ENNReal.ofReal (C * η)
  lapse : R.lapseError + R.lapseGradient ≤ ENNReal.ofReal (C * η)
  phase : ∀ i, (ph i).Bounds C η
  comparable : R.Comparable 2
  lapse_range : ∀ p, R.n p ∈ Icc (1/2:ℝ) 1
  leaf : ∀ s, R.lapseHessian s + R.ricciSize s ≤ ENNReal.ofReal (C * η)

namespace GeometryBounds

variable {R} {ph : Fin 2 → UnitPhase R} {C η : ℝ} (h : R.GeometryBounds ph C η)
include h

theorem ricci (s : R.J) : R.ricciSize s ≤ ENNReal.ofReal (C * η) :=
  (le_add_left le_rfl).trans (h.leaf s)

/-- The sum of the low norms of a signed reference. -/
theorem low : R.lapseError + R.lapseGradient + (⨆ s, R.low s) + (⨆ i, (ph i).flux) ≤
    ENNReal.ofReal (4 * C * η) := by
  have h₀ : 0 ≤ C * η := mul_nonneg (zero_le_two.trans h.constant) h.size.1.le
  have hl : (⨆ s, R.low s) ≤ ENNReal.ofReal (C * η) + ENNReal.ofReal (C * η) +
      ⨆ s, R.curvatureSize s := iSup_le fun s => by
    refine add_le_add ?_ (le_iSup R.curvatureSize s)
    rw [add_assoc]
    refine add_le_add ((le_add_right le_rfl).trans (h.leaf s)) (le_trans ?_ h.second)
    exact add_le_add (le_iSup R.kH1 s) (le_iSup R.dkSize s)
  calc R.lapseError + R.lapseGradient + (⨆ s, R.low s) + (⨆ i, (ph i).flux)
      ≤ ENNReal.ofReal (C * η) + (ENNReal.ofReal (C * η) + ENNReal.ofReal (C * η) +
          ⨆ s, R.curvatureSize s) + (⨆ i, (ph i).flux) :=
        add_le_add (add_le_add h.lapse hl) le_rfl
    _ = ENNReal.ofReal (C * η) + (ENNReal.ofReal (C * η) + ENNReal.ofReal (C * η)) +
          ((⨆ s, R.curvatureSize s) + (⨆ i, (ph i).flux)) := by
        rw [← add_assoc (ENNReal.ofReal (C * η)),add_assoc]
    _ ≤ ENNReal.ofReal (C * η) + (ENNReal.ofReal (C * η) + ENNReal.ofReal (C * η)) +
          ENNReal.ofReal (C * η) := add_le_add le_rfl h.curvature
    _ = ENNReal.ofReal (4 * C * η) := by
        rw [← ENNReal.ofReal_add h₀ h₀,← ENNReal.ofReal_add h₀ (add_nonneg h₀ h₀),
          ← ENNReal.ofReal_add (add_nonneg h₀ (add_nonneg h₀ h₀)) h₀]
        exact congrArg ENNReal.ofReal (by ring)

/-- With the Cartan remainder these are all fields of `st:global-maximal:reference`. -/
theorem reference (hr : R.remainder ≤ ENNReal.ofReal (C * η^2)) : R.ReferenceBounds ph C η where
  constant := one_le_two.trans h.constant
  size := h.size
  branches := .inr rfl
  curvature := h.curvature
  second := h.second
  lapse := h.lapse
  phase := h.phase
  remainder := hr

end GeometryBounds

end Curvature.Registration.UnitSlab
