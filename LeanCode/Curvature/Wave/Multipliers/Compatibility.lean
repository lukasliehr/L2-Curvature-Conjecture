import Curvature.Wave.Multipliers.Operator

/-!
# Multiplication across Sobolev orders

For `st:a3-linear-wave:multipliers` and its use in the support-independent
estimate, identify the operators through the common physical class.
This avoids any choice of joint exceptional sets over time.
-/

open Filter MeasureTheory
noncomputable section

namespace Curvature.Wave.Multipliers
open Sobolev

variable {d q m n : ℕ}

theorem lower_mulH (h : n ≤ m) {A : Field d m q} {B : Field d n q}
    (he : smoothBounded.field A = smoothBounded.field B) (u : H d q m) :
    lower (Nat.cast_le.mpr h) (mulH m A u) = mulH n B (lower (Nat.cast_le.mpr h) u) := by
  apply Hs.realPhysical_injective (Nat.cast_nonneg n)
  rw [physical_lower]
  have hv := mulH_ae B (lower (Nat.cast_le.mpr h) u)
  have hc : physical n (lower (Nat.cast_le.mpr h) u) = physical m u := physical_lower _ _ _
  rw [hc, ← he] at hv
  exact Lp.ext ((mulH_ae A u).trans hv.symm)

theorem mulH_cancel {A B : Field d m q}
    (he : ∀ x v, smoothBounded.field B x (smoothBounded.field A x v) = v)
    (u : H d q m) : mulH m B (mulH m A u) = u := by
  apply Hs.realPhysical_injective (Nat.cast_nonneg m)
  apply Lp.ext
  refine (mulH_ae B (mulH m A u)).trans ?_
  filter_upwards [mulH_ae A u] with x hx
  rw [hx,he]

end Curvature.Wave.Multipliers
