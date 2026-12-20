import Curvature.Extension.Ball.Density.Regular
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Lipschitz regularity of the first derivative

Split the segment at the sphere when endpoints are in different
pieces. The two Lipschitz estimates agree at that point and the two
segment lengths add to the original distance. This allows integration
by parts for Lipschitz functions across the interface.
-/

open Filter MeasureTheory Metric Set
open scoped NNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Ball.Density

open Sobolev

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f g : Domain d → E} {c x : Domain d} {R : ℝ}

private theorem glue_lipschitz {K : ℝ≥0} {s : Set (Domain d)} (hs : Convex ℝ s)
    (hi : LipschitzOnWith K f (s ∩ {y | ‖y-c‖ ≤ R}))
    (ho : LipschitzOnWith K f (s ∩ {y | R ≤ ‖y-c‖})) :
    LipschitzOnWith K f s := by
  have hm {x y : Domain d} (hx : x ∈ s) (hy : y ∈ s) (hx' : ‖x-c‖ ≤ R) (hy' : R ≤ ‖y-c‖) :
      dist (f x) (f y) ≤ K * dist x y := by
    have hc : Continuous (fun z : Domain d => ‖z-c‖) := by fun_prop
    obtain ⟨z, hz, he⟩ := (convex_segment (𝕜 := ℝ) x y).isPreconnected.intermediate_value
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) hc.continuousOn
      (show R ∈ Icc ‖x-c‖ ‖y-c‖ from ⟨hx',hy'⟩)
    have hzs := hs.segment_subset hx hy hz
    refine (dist_triangle _ (f z) _).trans ?_
    rw [← dist_add_dist_of_mem_segment hz, mul_add]
    exact add_le_add (hi.dist_le_mul _ ⟨hx,hx'⟩ _ ⟨hzs,he.le⟩)
      (ho.dist_le_mul _ ⟨hzs,he.ge⟩ _ ⟨hy,hy'⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total ‖x-c‖ R with hx'|hx' <;> rcases le_total ‖y-c‖ R with hy'|hy'
  · exact hi.dist_le_mul _ ⟨hx,hx'⟩ _ ⟨hy,hy'⟩
  · exact hm hx hy hx' hy'
  · rw [dist_comm, dist_comm x y]
    exact hm hy hx hy' hx'
  · exact ho.dist_le_mul _ ⟨hx,hx'⟩ _ ⟨hy,hy'⟩

variable [NormedSpace ℝ E]

private theorem Lipschitz_piece {s : Set (Domain d)} (hs : IsCompact s) (he : EqOn f g s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ 1 g x) :
    ∃ K : ℝ≥0, LipschitzOnWith K f s := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := g) hs
    (by
      intro x hx
      obtain ⟨K, t, ht, h⟩ := (hg _ hx).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩)
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [he hx, he hy]
  exact hK.dist_le_mul _ hx _ hy

namespace Cutoff

variable (χ : Cutoff d) (hR : 0 < R) (hf : SmoothAtBall f c R)

include hR hf in
theorem fderiv_lipschitz :
    ∃ K : ℝ≥0, LipschitzWith K (fderiv ℝ (χ.extend c R f)) := by
  let A := closedBall c (5*R/4)
  have hc : Continuous (fun z : Domain d => ‖z-c‖) := by fun_prop
  have hk : IsCompact A := isCompact_closedBall _ _
  let D := fderiv ℝ (χ.extend c R f)
  have hi : EqOn D (fderiv ℝ f) (A ∩ {y | ‖y-c‖ ≤ R}) := by
    intro x hx
    exact (χ.extend_hasFDeriv hR hf x).fderiv.trans (if_pos hx.2)
  have ho : EqOn D (fderiv ℝ (χ.outside c R f)) (A ∩ {y | R ≤ ‖y-c‖}) := by
    intro x hx
    unfold D
    rw [(χ.extend_hasFDeriv hR hf x).fderiv]
    split
    · exact (χ.outside_deriv_boundary hR hf (le_antisymm ‹_› hx.2)).symm
    · rfl
  obtain ⟨K, hK⟩ := Lipschitz_piece
    (hk.inter_right (isClosed_le hc continuous_const)) hi fun x hx =>
      (hf x (mem_closedBall_iff_norm.mpr hx.2)).fderiv_right
        (by simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_le_of_coe_top_le_withTop le_rfl (1 + 1))
  obtain ⟨L, hL⟩ := Lipschitz_piece
    (hk.inter_right (isClosed_le continuous_const hc)) ho fun x hx =>
      (χ.outside_smooth hR hf hx.2).fderiv_right
        (by simpa only [Nat.cast_add, Nat.cast_one] using ENat.natCast_le_of_coe_top_le_withTop le_rfl (1 + 1))
  have hl := glue_lipschitz (s := A) (convex_closedBall _ _)
    (hK.weaken (le_max_left K L)) (hL.weaken (le_max_right K L))
  have hz (x : Domain d) (hx : 5*R/4 ≤ ‖x-c‖) : D x = 0 := by
    exact (χ.extend_zero hR f hx).fderiv_eq.trans (fderiv_const_apply _)
  have hu : LipschitzOnWith (max K L) D univ := by
    apply glue_lipschitz (c := c) (R := 5*R/4) convex_univ
    · exact hl.mono fun _ hx => mem_closedBall_iff_norm.mpr hx.2
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [hz x hx.2, hz y hy.2, dist_self]
      positivity
  exact ⟨max K L, LipschitzWith.of_dist_le_mul fun x y =>
    hu.dist_le_mul _ (mem_univ x) _ (mem_univ y)⟩

include hR hf in
theorem smooth_off_sphere (hx : ‖x-c‖ ≠ R) : ContDiffAt ℝ ∞ (χ.extend c R f) x := by
  have hc : Continuous (fun z : Domain d => ‖z-c‖) := by fun_prop
  rcases lt_or_gt_of_ne hx with h|h
  · apply (hf x (mem_closedBall_iff_norm.mpr h.le)).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact if_pos (show ‖y-c‖ < R from hy).le
  · apply (χ.outside_smooth hR hf h.le).congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact if_neg (show R < ‖y-c‖ from hy).not_ge

end Cutoff
end Curvature.Extension.Ball.Density
