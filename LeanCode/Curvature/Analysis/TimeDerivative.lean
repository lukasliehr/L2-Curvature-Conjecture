import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Norm derivatives on a real interval

Definition 6.18 (`st:hilbert-a:Cr`). Use total representatives restricted to
the interval. All derivative and continuity statements refer to that set.
We prove the equivalence with the successive norm derivatives in the
blueprint, including at the included endpoints of a nondegenerate interval.
-/

open Filter Set Topology
open scoped ContDiff

namespace Curvature.Time

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {I : Set ℝ} {w : ℝ → Y} {t : ℝ} {v : Y}

/-- Nondegeneracy supplies uniqueness at every point, even when the interval
is half-open or unbounded. -/
theorem uniqueDiff (hI : I.OrdConnected) (hne : I.Nontrivial) : UniqueDiffOn ℝ I := by
  have hc : Convex ℝ I := hI.convex
  exact uniqueDiffOn_convex hc (hc.nontrivial_iff_nonempty_interior.mp hne)

/-- The exact increment limit, including the admissible side of the endpoint. -/
theorem hasDerivWithinAt_iff_increment :
    HasDerivWithinAt w v I t ↔
      Tendsto (fun h : ℝ => ‖h⁻¹ • (w (t + h) - w t) - v‖)
        (𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ I}] 0) (𝓝 0) := by
  have tr : map (fun h : ℝ => t + h) (𝓝[{h : ℝ | h ≠ 0 ∧ t + h ∈ I}] 0) =
      𝓝[I \ {t}] t := by
    have he : (fun h : ℝ => t + h) ⁻¹' (I \ {t}) = {h : ℝ | h ≠ 0 ∧ t + h ∈ I} := by
      ext h
      simp [and_comm]
    rw [← he]
    simpa using (Homeomorph.addLeft t).isOpenEmbedding.map_nhdsWithin_preimage_eq (I \ {t}) 0
  rw [hasDerivWithinAt_iff_tendsto_slope, ← tr, tendsto_map'_iff,
    tendsto_iff_norm_sub_tendsto_zero]
  simp only [Function.comp_def, slope_def_module, add_sub_cancel_left]

theorem derivative_unique (hI : I.OrdConnected) (hne : I.Nontrivial) (ht : t ∈ I)
    {v' : Y} (h : HasDerivWithinAt w v I t) (h' : HasDerivWithinAt w v' I t) : v = v' :=
  (h.derivWithin (uniqueDiff hI hne t ht)).symm.trans (h'.derivWithin (uniqueDiff hI hne t ht))

/-- Successive continuous within-derivatives up to order `r`. Only the values of
the chosen representatives on `I` enter the definition. -/
structure IsJet (I : Set ℝ) (r : ℕ∞) (w : ℝ → Y) (u : ℕ → ℝ → Y) : Prop where
  base : EqOn (u 0) w I
  continuous : ∀ j : ℕ, (j : ℕ∞) ≤ r → ContinuousOn (u j) I
  derivative : ∀ j : ℕ, (j : ℕ∞) < r → ∀ t ∈ I, HasDerivWithinAt (u j) (u (j + 1) t) I t

variable {r : ℕ∞} {u : ℕ → ℝ → Y}

theorem IsJet.eq_iterated (h : IsJet I r w u) (hs : UniqueDiffOn ℝ I)
    (j : ℕ) (hj : (j : ℕ∞) ≤ r) : EqOn (u j) (iteratedDerivWithin j w I) I := by
  induction j with
  | zero => simpa only [iteratedDerivWithin_zero] using h.base
  | succ j ih =>
    have hj' : (j : ℕ∞) < r := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hj
    have eq := ih hj'.le
    intro x hx
    rw [iteratedDerivWithin_succ]
    exact ((h.derivative j hj' x hx).congr (fun _ hy => (eq hy).symm)
      (eq hx).symm |>.derivWithin (hs x hx)).symm

/-- On intervals with at least two points, none of the data stored in a jet
are extra hypotheses beyond ordinary `ContDiffOn`. -/
theorem contDiffOn_iff_jet (hs : UniqueDiffOn ℝ I) :
    ContDiffOn ℝ r w I ↔ ∃ u, IsJet I r w u := by
  rw [contDiffOn_iff_continuousOn_differentiableOn_deriv hs]
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨fun j => iteratedDerivWithin j w I, ?_, hc, ?_⟩
    · simp [Set.EqOn]
    · intro j hj x hx
      rw [iteratedDerivWithin_succ]
      exact (hd j hj x hx).hasDerivWithinAt
  · rintro ⟨u, h⟩
    constructor
    · exact fun j hj => (h.continuous j hj).congr (h.eq_iterated hs j hj).symm
    · intro j hj x hx
      have eq := h.eq_iterated hs j hj.le
      exact ((h.derivative j hj x hx).congr (fun _ hy => (eq hy).symm)
        (eq hx).symm).differentiableWithinAt

theorem smooth_iff_finite_jets (hs : UniqueDiffOn ℝ I) :
    ContDiffOn ℝ ∞ w I ↔ ∀ m : ℕ, ∃ u, IsJet I m w u := by
  rw [contDiffOn_infty]
  exact forall_congr' fun m => contDiffOn_iff_jet (r := m) hs

end Curvature.Time
