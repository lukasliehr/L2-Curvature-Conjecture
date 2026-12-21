import Curvature.Wave.FrequencyCutoff
import Curvature.Wave.SmoothEvolution

/-!
# Compatibility of order inclusions with the spatial operators

The same Fourier class gives composition of inclusions. Uniqueness of
the real weak derivative identifies the two routes to a lower-order
spatial partial in `st:a3-linear-wave:support-independent`.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Wave
open Sobolev

variable {d q m n : ℕ} {r s t : ℝ}

theorem lower_lower (h : r ≤ s) (h' : s ≤ t) (u : H d q t) :
    lower h (lower h' u) = lower (h.trans h') u := by
  apply Subtype.ext
  apply Hs.frequency_ext
  exact ((lower_frequency h _).trans (lower_frequency h' u)).trans
    (lower_frequency (h.trans h') u).symm

theorem Cutoff.lower_H (P : Cutoff) (h : r ≤ s) (u : Wave.H d q s) :
    lower h (P.H s u) = P.H r (lower h u) := by
  cases P with
  | none => rfl
  | some N => exact lower_project N h u

theorem lower_spatialPartial (hn : n ≤ m) (j : Fin d) (u : H d q ↑(m+1 : ℕ)) :
    lower (Nat.cast_le.mpr hn) (spatialPartial m j u) =
      spatialPartial n j (lower (Nat.cast_le.mpr (Nat.succ_le_succ hn)) u) := by
  apply Hs.realPhysical_injective (Nat.cast_nonneg n)
  rw [physical_lower]
  have hw := spatialPartial_weak n j (lower (Nat.cast_le.mpr (Nat.succ_le_succ hn)) u)
  have he : physical (n+1) (lower (Nat.cast_le.mpr (Nat.succ_le_succ hn)) u) = physical (m+1) u :=
    physical_lower _ _ _
  rw [he] at hw
  apply Lp.ext
  simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using
    (spatialPartial_weak m j u).unique hw

end Curvature.Wave
