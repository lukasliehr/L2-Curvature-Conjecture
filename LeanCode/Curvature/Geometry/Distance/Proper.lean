import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Compact balls from approximate segments

The metric step of `st:geometry:riemannian-distance`. The hypotheses
come from cutting a path of nearly minimal length. The proof uses
compact neighbourhoods and a first possible radius of noncompactness.
-/

open Metric Set

namespace Curvature

/-- A point of a nearly shortest path after traveling length `r`. -/
def HasApproximateSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ r ε : ℝ, 0 ≤ r → r ≤ dist x y → 0 < ε →
    ∃ z, dist x z ≤ r ∧ dist z y < dist x y - r + ε

namespace HasApproximateSegments

variable {X : Type*} [MetricSpace X] (h : HasApproximateSegments X)
    {x : X} {r R δ : ℝ}

include h

theorem subset_thickening (hr : 0 ≤ r) (hδ : 0 < δ) (hR : R < r + δ) :
    closedBall x R ⊆ thickening δ (closedBall x r) := by
  intro y hy
  rw [mem_thickening_iff]
  rcases le_total (dist x y) r with hxy | hxy
  · exact ⟨y, mem_closedBall'.mpr hxy, by simpa using hδ⟩
  have hd := mem_closedBall'.mp hy
  obtain ⟨z, hz, hzy⟩ := h x y r (r + δ - R) hr hxy (sub_pos.mpr hR)
  exact ⟨z, mem_closedBall'.mpr hz, by rw [dist_comm]; linarith⟩

/-- Uniform compactness extends across an attained radius. -/
theorem extend_radius [LocallyCompactSpace X] (hr : 0 ≤ r) (hc : IsCompact (closedBall x r)) :
    ∃ R > r, IsCompact (closedBall x R) := by
  obtain ⟨L, hL, hsub, _⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  obtain ⟨δ, hδ, ht⟩ := hc.exists_thickening_subset_open isOpen_interior hsub
  refine ⟨r + δ / 2, by linarith, hL.of_isClosed_subset isClosed_closedBall ?_⟩
  exact ((h.subset_thickening hr hδ (by linarith : r + δ / 2 < r + δ)).trans ht).trans
    interior_subset

/-- An increasing limit of compact radii still has compact closed ball.
The covering centres are chosen on one smaller compact ball. -/
theorem compact_limit [CompleteSpace X] (hR : 0 ≤ R)
    (hc : ∀ r < R, IsCompact (closedBall x r)) :
    IsCompact (closedBall x R) := by
  rcases hR.eq_or_lt with rfl | hR
  · rw [closedBall_zero]
    exact isCompact_singleton
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨Metric.totallyBounded_iff.mpr ?_, isClosed_closedBall.isComplete⟩
  intro ε hε
  let r := max 0 (R - ε / 4)
  have hr : r < R := max_lt hR (by linarith)
  have ht : closedBall x R ⊆ thickening (ε / 2) (closedBall x r) :=
    h.subset_thickening (le_max_left _ _) (by positivity)
      (by dsimp [r]; linarith [le_max_right (0 : ℝ) (R - ε / 4)])
  obtain ⟨t, htf, hcov⟩ :=
    Metric.totallyBounded_iff.mp (hc r hr).totallyBounded (ε / 2) (by positivity)
  refine ⟨t, htf, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp (ht hy)
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (hcov hz)
  have hza' := mem_ball.mp hza
  exact mem_iUnion₂.mpr ⟨a, ha, mem_ball.mpr (by linarith [dist_triangle y z a])⟩

/-- A complete locally compact metric space with approximate segments
is proper. Radii can be negative, zero or positive. -/
theorem proper [CompleteSpace X] [LocallyCompactSpace X] : ProperSpace X := by
  constructor
  intro x r
  by_contra hr
  let S := {t : ℝ | ¬ IsCompact (closedBall x t)}
  have hS : S.Nonempty := ⟨r, hr⟩
  have hlo : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    by_contra! hneg
    exact ht (by rw [closedBall_eq_empty.mpr hneg]; exact isCompact_empty)
  have hb : BddBelow S := ⟨0, fun t ht ↦ hlo t ht⟩
  have h0 : 0 ≤ sInf S := le_csInf hS hlo
  have hc : IsCompact (closedBall x (sInf S)) := by
    apply h.compact_limit h0
    intro t ht
    exact by_contra fun hbad ↦ ht.not_ge (csInf_le hb (show t ∈ S from hbad))
  obtain ⟨R, hR, hcompact⟩ := h.extend_radius h0 hc
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt hS hR
  exact ht (hcompact.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall hlt.le))

end HasApproximateSegments
end Curvature
