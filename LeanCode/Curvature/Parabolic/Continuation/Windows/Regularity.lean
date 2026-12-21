import Curvature.Parabolic.Continuation.Windows.Overlaps

/-!
# Smoothness and bounds on every closed restart window

For `st:fd023-1:restart-windows` retain the actual parameter maps
in the closed interval path spaces. Any compact parameter subset
admits one bound per jet, uniform across the finite family.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Windows
open Sobolev (Domain Hs MultiIndex)
variable {d : ℕ} {p : Parameters d} {l : p.Λ}

namespace Cover
variable (C : Cover p l) {i : ℕ}

theorem joint (hi : i ≤ C.n) : ContDiffOn ℝ ∞ (C.window i hi).family.value
    (Pointwise.strip (C.b i) (C.b i+C.T) C.U) :=
  (C.window i hi).family.joint

theorem smooth_paths (hi : i ≤ C.n) (j : ℕ) :
    ContDiffOn ℝ ∞ ((C.window i hi).family.V 0 j) C.U :=
  (C.window i hi).family.smooth 0 j

theorem smooth_time (hi : i ≤ C.n) {z : Domain d} (hz : z ∈ C.U) (j : ℕ) :
    ContDiffOn ℝ ∞ ((C.window i hi).family.sectionAt 0 j z) (Icc (C.b i) (C.b i+C.T)) :=
  (path (C.window i hi).family hz).smooth j _ _ (lt_add_of_pos_right _ C.positive) Subset.rfl

theorem mixed (hi : i ≤ C.n) {K : Set (Domain d)} (hk : IsCompact K) (hs : K ⊆ C.U)
    {m : ℕ} (e : Fin m → Pointwise.Point (Domain d)) (α : MultiIndex m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Pointwise.strip (C.b i) (C.b i+C.T) K,
      ‖Mixed.derivsWithin e α (C.window i hi).family.value
        (Pointwise.strip (C.b i) (C.b i+C.T) C.U) z‖ ≤ B :=
  ((C.window i hi).family.mixed hk hs e α).2

end Cover
end Curvature.Parabolic.Continuation.Windows
