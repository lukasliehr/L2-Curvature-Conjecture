import Curvature.SpatialCap.Cut.Size
import Curvature.ScalarRegion.MetricNorm

/-!
# The cost of the smooth fills

For `st:a2-spatial-cap:cut`, use the slice metric on the fixed part.
Changing first to the Euclidean metric and then to the graph metric
costs Λ^(5/2) on the graph part. The remaining error tends to zero
by continuity of measure from above, also for infinite right sides.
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


open ScalarRegion.MetricNorm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {z : ChartPoint → E}

omit [FiniteDimensional ℝ E] in
theorem size_fixed (hz : ChartSmooth p.K z) (s : ℝ) (n : ℕ) :
    size (sliceForm C s) (R.cut s) (R.fill s n z) (fderiv ℝ (R.fill s n z)) ≤ R.cutH1 s z := by
  refine le_trans (le_of_eq (FillSize.congr _ (R.cut_measurable s) ?_)) (R.cut_size hz s)
  intro x hx
  exact (R.fill_fixed s n hx).fun_comp z

theorem size_slice (C : Cylinder p) (hs : s ∈ times) {A : Set X} (hA : MeasurableSet A)
    (f : X → E) :
    size (sliceForm C s) A f (fderiv ℝ f) ≤
      ENNReal.ofReal (p.Λ^(5/4:ℝ)) * euclideanSize A f (fderiv ℝ f) :=
  (ScalarRegion.MetricNorm.comparison p.one_le hA
    (.of_forall fun x _ _ => C.symm (z := (s,x)) ⟨hs,trivial⟩ _ _)
    (.of_forall fun x => C.comparison (s,x) ⟨hs,trivial⟩)
    ((form_smooth C hs).continuous.continuousOn.aestronglyMeasurable hA) f (fderiv ℝ f)).1

theorem size_graph (hs : s ∈ p.window) (z : ChartPoint → E) :
    size (sliceForm C s) (ball 0 p.RU) (z ∘ R.graph) (fderiv ℝ (z ∘ R.graph)) ≤
      ENNReal.ofReal (p.Λ^(5/2:ℝ)) * R.graphH1 z := by
  have hc : ContinuousOn R.metric (ball 0 p.RU) :=
    R.graph_form_smooth.continuousOn.mono (ball_subset_ball (p.outer.trans p.margin).le)
  have he : ENNReal.ofReal (p.Λ^(5/2:ℝ)) =
      ENNReal.ofReal (p.Λ^(5/4:ℝ)) * ENNReal.ofReal (p.Λ^(5/4:ℝ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg p.Λ_pos.le _),← Real.rpow_add p.Λ_pos]
    norm_num
  rw [← R.graph_size,he,mul_assoc]
  refine (size_slice C (p.window_subset hs) measurableSet_ball _).trans (mul_le_mul_right ?_ _)
  refine (ScalarRegion.MetricNorm.comparison p.one_le measurableSet_ball ?_ ?_
    (hc.aestronglyMeasurable measurableSet_ball) _ _).2
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact fun _ _ => C.symm (p.subset
      (R.graph_sub (ball_subset_ball (p.outer.trans p.margin).le hx))) _ _
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact R.comparison x (ball_subset_ball p.outer.le hx)

theorem size_part (hs : s ∈ p.window) (z : ChartPoint → E) (n : ℕ) :
    size (sliceForm C s) (R.graphPart s n) (R.fill s n z) (fderiv ℝ (R.fill s n z)) ≤
      ENNReal.ofReal (p.Λ^(5/2:ℝ)) * R.graphH1 z := by
  have he (x : X) (hx : x ∈ R.graphPart s n) : R.fill s n z =ᶠ[𝓝 x] z ∘ R.graph :=
    (R.fill_late s n (ball_outer hs hx.1) hx.2).fun_comp z
  rw [FillSize.congr _ (R.graphPart_measurable hs n) he]
  exact (FillSize.mono _ _ _ (fun _ hx => ball_sub hs (ball_subset_closedBall hx.1))).trans
    (R.size_graph hs z)

theorem fill_limit (hs : s ∈ p.window) (hz : ChartSmooth p.K z)
    {A c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hu : ∀ n, A ≤ c * size (sliceForm C s) (ball 0 (p.R s))
      (R.fill s n z) (fderiv ℝ (R.fill s n z))) :
    A ≤ c * (R.cutH1 s z + ENNReal.ofReal (p.Λ^(5/2:ℝ)) * R.graphH1 z) := by
  obtain ⟨K,_,hb⟩ := R.fill_bound hs hz
  let L := R.cutH1 s z + ENNReal.ofReal (p.Λ^(5/2:ℝ)) * R.graphH1 z
  let B := ENNReal.ofReal (p.Λ^(5/4:ℝ)) * (ENNReal.ofReal K + ENNReal.ofReal (3*K))
  have hB : B ≠ ⊤ := by simp [B,ENNReal.mul_ne_top]
  have hw : Tendsto (fun n => c * (L + volume (R.band s n) ^ (1 / 2 : ℝ) * B))
      atTop (𝓝 (c * L)) := by
    have hh : Continuous (fun x : ℝ≥0∞ => c * (L + x ^ (1 / 2 : ℝ) * B)) :=
      (ENNReal.continuous_const_mul hc).comp (continuous_const.add
        ((ENNReal.continuous_mul_const hB).comp ENNReal.continuous_rpow_const))
    simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1 / 2),
      zero_mul,add_zero] using (hh.tendsto 0).comp (R.band_volume hs)
  refine ge_of_tendsto' hw fun n => (hu n).trans (mul_le_mul_right ?_ c)
  refine (FillSize.mono _ _ _ (R.band_cover s n)).trans ((FillSize.union _ _ _ _ _).trans
    (add_le_add ((FillSize.union _ _ _ _ _).trans
      (add_le_add (R.size_fixed hz s n) (R.size_part hs z n))) ?_))
  refine (size_slice C (p.window_subset hs) (R.band_measurable hs n) _).trans ?_
  unfold B
  rw [mul_left_comm (volume _ ^ (1 / 2 : ℝ))]
  exact mul_le_mul_right (FillSize.euclidean_bound (R.band_measurable hs n)
    (fun x hx => hb n x hx.1)) _

end Region
end Curvature.SpatialCap
