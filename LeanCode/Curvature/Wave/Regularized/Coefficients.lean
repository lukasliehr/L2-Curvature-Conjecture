import Curvature.Wave.Equation
import Curvature.Wave.SupportBound.Inverse

/-!
# Coefficient operators in the regularized wave equation

For `st:a3-linear-wave:euclidean`, operate on the full real Sobolev
classes. The coefficient inverse is the same pointwise inverse at
every order. The spatial operator is smooth in time as a bounded
operator losing one derivative.
-/

open Filter MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Wave.System.Bounded

open Multipliers (mulH multiplication_smooth mulH_cancel lower_mulH)

variable {d q m n : ℕ} {S : System d q} {T lam Λ t : ℝ} (h : S.Bounded T lam Λ)

/-- The order-m multiplier by the inverse of the leading coefficient. -/
def inverse (m : ℕ) (t : ℝ) : H d q m →L[ℝ] H d q m :=
  mulH m (h.inv₀ m t)

theorem inverse_smooth (m : ℕ) : ContDiffOn ℝ ∞ (h.inverse m) (Icc 0 T) :=
  (multiplication_smooth h.time
    (Multipliers.inverse_smooth h.A₀_smooth h.positive (fun p hp v => (h.coercive p hp v).1))
    (Multipliers.inverse_boundedMixed h.time h.A₀_smooth h.positive
      (fun p hp v => (h.coercive p hp v).1) h.A₀_bounded) m).1

theorem inverse_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ‖h.inverse m t‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := h.inverse m) (h.inverse_smooth m).continuousOn
  exact ⟨max C 0,le_max_right _ _,fun t ht => (hC t ht).trans (le_max_left _ _)⟩

theorem inverse_cancel (m : ℕ) (ht : t ∈ Icc 0 T) (u : H d q m) :
    h.inverse m t (mulH m (h.a₀ m t) u) = u :=
  h.inv₀_cancel m ht u

theorem cancel_inverse (m : ℕ) (ht : t ∈ Icc 0 T) (u : H d q m) :
    mulH m (h.a₀ m t) (h.inverse m t u) = u := by
  unfold inverse inv₀ a₀
  apply mulH_cancel
  intro x v
  rw [BoundedMixed.field_zero _ _ _ _ ht,BoundedMixed.field_zero _ _ _ _ ht]
  exact (Multipliers.coercive_invertible h.positive
    (fun z => (h.coercive (t,x) ht z).1)).self_apply_inverse v

theorem lower_inverse (hnm : n ≤ m) (ht : t ∈ Icc 0 T) (u : H d q m) :
    lower (Nat.cast_le.mpr hnm) (h.inverse m t u) =
      h.inverse n t (lower (Nat.cast_le.mpr hnm) u) := by
  unfold inverse inv₀
  apply lower_mulH hnm
  rw [BoundedMixed.field_zero _ _ _ _ ht,BoundedMixed.field_zero _ _ _ _ ht]

theorem leading_smooth (m : ℕ) :
    ContDiffOn ℝ ∞ (fun t => mulH m (h.a₀ m t)) (Icc 0 T) :=
  (multiplication_smooth h.time h.A₀_smooth h.A₀_bounded m).1

theorem spatial_smooth (j : Fin d) (m : ℕ) :
    ContDiffOn ℝ ∞ (fun t => mulH m (h.a j m t)) (Icc 0 T) :=
  (multiplication_smooth h.time (h.A_smooth j) (h.A_bounded j) m).1

theorem zeroth_smooth (m : ℕ) :
    ContDiffOn ℝ ∞ (fun t => mulH m (h.b m t)) (Icc 0 T) :=
  (multiplication_smooth h.time h.B_smooth h.B_bounded m).1

theorem principal_smooth (m : ℕ) : ContDiffOn ℝ ∞ (h.principal m) (Icc 0 T) := by
  unfold principal
  refine ContDiffOn.add (ContDiffOn.sum fun j _ => ?_) ?_
  · exact (h.spatial_smooth j m).clm_comp contDiffOn_const
  · exact (h.zeroth_smooth m).clm_comp contDiffOn_const

theorem principal_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ‖h.principal m t‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := h.principal m) (h.principal_smooth m).continuousOn
  exact ⟨max C 0,le_max_right _ _,fun t ht => (hC t ht).trans (le_max_left _ _)⟩

end Curvature.Wave.System.Bounded
