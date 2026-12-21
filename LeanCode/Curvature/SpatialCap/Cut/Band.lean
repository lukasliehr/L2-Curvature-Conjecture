import Curvature.SpatialCap.Cut.Fill

/-!
# Vanishing measure of the transition region

The portion strictly above the cut and outside the graph part
shrinks to the empty set. This leaves the entire equality level
in the cut, without any condition on its measure.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p}

namespace Region

variable (R : Region C) {s : ℝ} {x : X}


def graphPart (s : ℝ) (n : ℕ) :=
  {x ∈ ball (0:X) (p.R s) | 2 < ((n:ℝ)+1)*(R.h x-s)}

def band (s : ℝ) (n : ℕ) :=
  ball (0:X) (p.R s) \ (R.cut s ∪ R.graphPart s n)

theorem ball_sub (hs : s ∈ p.window) :
    closedBall (0:X) (p.R s) ⊆ ball 0 p.RU :=
  closedBall_subset_ball ((p.radius hs).2.trans_lt p.inner)

theorem ball_outer (hs : s ∈ p.window) :
    ball (0:X) (p.R s) ⊆ ball 0 p.R₂ :=
  ball_subset_ball ((p.radius hs).2.trans_lt ((p.inner.trans p.outer).trans p.margin)).le

theorem graphPart_measurable (hs : s ∈ p.window) (n : ℕ) :
    MeasurableSet (R.graphPart s n) := by
  let B := ball (0:X) (p.R s)
  have hc : ContinuousOn (fun x => ((n:ℝ)+1)*(R.h x-s)) B :=
    continuousOn_const.mul ((R.h_smooth.continuousOn.mono (ball_outer hs)).sub continuousOn_const)
  have he : R.graphPart s n =
      Subtype.val '' {x : B | 2 < ((n:ℝ)+1)*(R.h x.val-s)} := by
    ext x
    exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩
  rw [he]
  exact measurableSet_ball.subtype_image (measurableSet_lt measurable_const hc.restrict.measurable)

theorem band_measurable (hs : s ∈ p.window) (n : ℕ) : MeasurableSet (R.band s n) :=
  measurableSet_ball.diff ((R.cut_measurable s).union (R.graphPart_measurable hs n))

theorem band_cover (s : ℝ) (n : ℕ) :
    ball (0:X) (p.R s) ⊆ (R.cut s ∪ R.graphPart s n) ∪ R.band s n := by
  intro x hx
  by_cases hh : x ∈ R.cut s ∪ R.graphPart s n
  · exact Or.inl hh
  · exact Or.inr ⟨hx,hh⟩

theorem band_strict (hs : s ∈ p.window) {n : ℕ} (hx : x ∈ R.band s n) :
    0 < R.h x - s :=
  sub_pos.mpr (lt_of_not_ge fun hh =>
    hx.2 (Or.inl (R.cut_iff.mpr ⟨hs,ball_subset_closedBall hx.1,hh⟩)))

theorem band_decreasing (hs : s ∈ p.window) : Antitone (R.band s) := by
  intro n m hnm x hx
  refine ⟨hx.1,?_⟩
  rintro (hc | ⟨hb,hh⟩)
  · exact hx.2 (Or.inl hc)
  · have hn : (n:ℝ) ≤ m := by exact_mod_cast hnm
    exact hx.2 (Or.inr ⟨hb,hh.trans_le (mul_le_mul_of_nonneg_right
      (add_le_add_left hn _) (R.band_strict hs hx).le)⟩)

theorem band_volume (hs : s ∈ p.window) :
    Tendsto (fun n => volume (R.band s n)) atTop (𝓝 0) := by
  have he : (⋂ n, R.band s n) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have hb := mem_iInter.mp hx
    obtain ⟨n,hn⟩ := (Transition.large (R.band_strict hs (hb 0))).exists
    exact (hb n).2 (Or.inr ⟨(hb n).1,hn⟩)
  have hv : volume (R.band s 0) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
  have hh := tendsto_measure_iInter_atTop
    (fun n => (R.band_measurable hs n).nullMeasurableSet) (R.band_decreasing hs) ⟨0,hv.ne⟩
  rw [he,measure_empty] at hh
  exact hh

end Region
end Curvature.SpatialCap
