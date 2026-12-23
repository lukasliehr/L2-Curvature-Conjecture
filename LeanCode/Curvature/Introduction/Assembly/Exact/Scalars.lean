import Curvature.Introduction.Assembly.InitialDatum
import Curvature.Introduction.Development.VolumeUpper

/-!
# Exact real sizes of a datum

First assertion of Lemma 1.18 (`st:ff001-1:exact`). The unit volume
radius of a nonempty three-manifold is finite. Both extended sizes
are therefore recovered from their real values, and an asymptotically
flat datum of finite sizes is a bounded datum at these real numbers.
-/

open scoped ENNReal
noncomputable section

namespace Curvature.MaximalData

universe u

variable (D : MaximalData.{u})

/-- The real sizes `M` and `ν`. Only the volume radius needs a strict
lower bound. -/
theorem exact_sizes (hP : D.P 0 < ⊤) (hv : 0 < volumeRadius D.metric 1) :
    0 ≤ (D.P 0).toReal ∧ 0 < (volumeRadius D.metric 1).toReal ∧
      ENNReal.ofReal (D.P 0).toReal = D.P 0 ∧
      ENNReal.ofReal (volumeRadius D.metric 1).toReal = volumeRadius D.metric 1 := by
  have hu := (volumeRadius.upper D.metric).2.1
  exact ⟨ENNReal.toReal_nonneg,ENNReal.toReal_pos hv.ne' hu.ne,
    ENNReal.ofReal_toReal hP.ne,ENNReal.ofReal_toReal hu.ne⟩

/-- The unchanged datum is bounded at its own real sizes. -/
theorem exact_datum (ha : D.AsymptoticallyFlat) (hv : 0 < volumeRadius D.metric 1)
    (hP : ∀ m, D.P m < ⊤) :
    ∃ B : BoundedDatum.{u} (D.P 0).toReal (volumeRadius D.metric 1).toReal, B.data = D := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := D.exact_sizes (hP 0) hv
  exact (BoundedDatum.exists_iff D).mpr ⟨h₀,h₁,ha,h₂.ge,h₃.le,hP⟩

end Curvature.MaximalData
