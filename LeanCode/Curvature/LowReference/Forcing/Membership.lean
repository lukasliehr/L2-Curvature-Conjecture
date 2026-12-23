import Curvature.LowReference.Forcing.SourcePath
import Curvature.LowReference.Prefix.LeafBounds

/-!
# Membership in the source space on the normal record

For `st:fd180-2:forcing`. The labelled product of a normal record and the product of its normal
data are the same framed product. So a smooth real function whose slices form a continuous path in
the real energy space is an element of `𝔉` on the labelled product, and its norm in `𝔉` is the
norm in `L²(dV)` of its frame gradient.
-/

open Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.NormalRecord

open Bel (ChartPoint)
open Initial.Annulus (Parameters)
open Optical.Lapse (EnergyCurve Realizes slab)
open Optical.NormalizedPhase.Interval
open ProductSlab (HomForcing)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
  {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

namespace Record

/-- The labelled product and the product of the normal data are the same framed product. -/
theorem labelled_framed : N.datum.geometry.labelled.toFramed = N.normalData.product := rfl

/-- The class in the source space of a smooth function with a continuous path of slices. -/
theorem exists_forcing {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab N.S))
    (h : EnergyCurve N.S f) : ∃ F : HomForcing 0 N.S, Realizes F f ∧
      N.datum.geometry.labelled.homNorm N.datum.geometry.labelled.full F =
        N.datum.framed.bulk (N.datum.framed.ds f) := by
  obtain ⟨_,F,-,-,-,hF⟩ := h.exists_source
  exact ⟨F,hF,N.normalData.homNorm_bulk hf hF⟩

end Record

end Curvature.NormalRecord
