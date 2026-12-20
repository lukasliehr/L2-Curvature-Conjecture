import Curvature.Harmonic.GluedMetric.Error
import Curvature.Harmonic.GluedMetric.Charts
import Curvature.Harmonic.GluedMetric.Cover
import Curvature.Harmonic.MetricChange

/-!
# Convergence of the metric in the glued coordinates

Lemma 17.60 (`st:fd019-3:glued-metric`). Choose the constants separately
for the finite family of labels. The local bounds tend to zero on the
same tail, with no uniformity requirement on the shapes of the images.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.EuclideanData

open MetricChange
open Finish (beta)
local notation "I" => 𝓘(ℝ, X)
universe u v
variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A)

/-- A bound for the contribution of one chart. The target patch may vary
arbitrarily with the index and is chosen after the majorant. -/
theorem patch_estimate (a : A) :
    ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ χ : OpenPartialHomeomorph X X, χ.source ⊆ D.patch a →
        EqOn (D.localMap a n) χ χ.source → ContDiffOn ℝ ∞ χ.symm χ.target →
        targetSize χ.target
          (changed (metricMatrix (D.χ a n) (g (D.start+n))) χ.symm - 1) ≤ b n := by
  obtain ⟨K,hK,hd⟩ := D.metric_data a
  obtain ⟨C,_,hb⟩ := metric_change (le_max_left 1 (2*s)) hK
  have hs : D.patch a ⊆ ball 0 (max 1 (2*s)) :=
    (D.patch_subset a).trans (ball_subset_ball (le_max_right _ _))
  have hl := D.metric_error a
  have hm := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) hl (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hm
  refine ⟨_,hm,?_⟩
  filter_upwards [hd,hl.eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤))] with n hn hh
  exact fun χ hD hy hz => hb hn hs χ hD hy hz hh

variable (z : ∀ n : ℕ, OpenPartialHomeomorph (M (D.start+n)) X)

/-- The asserted limit with the stronger sum of derivative norms. -/
theorem glued_target (hz : ∀ᶠ n in atTop, z n ∈ maximalAtlas I ∞ (M (D.start+n)) ∧
    (z n).source = (hg _).spatialBall (p _) 8 ∩ D.glued n ⁻¹' ball 0 7 ∧
    (z n).target = ball 0 7 ∧ EqOn (z n) (D.glued n) (z n).source) :
    Tendsto (fun n => targetSize (ball 0 4) (metricMatrix (z n) (g (D.start+n)) - 1))
      atTop (𝓝 0) := by
  choose b hb h using D.patch_estimate
  have ht := tendsto_finsetSum Finset.univ fun a _ => hb a
  rw [Finset.sum_const_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => zero_le)
  filter_upwards [hz,D.representation_bound,eventually_all.mpr h] with n hn hR he
  obtain ⟨χ,hc,hχ⟩ := D.glued_charts n (z n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 hR
  apply (target_cover (V := fun a => (χ a).target) hc _).trans
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨hs,_,hy,hi,heq⟩ := hχ a
  rw [targetSize_congr (χ a).open_target heq]
  exact he a (χ a) hs hy hi

/-- On any common tail of glued charts, both error norms are finite
eventually and their sum in the square-sum convention tends to zero. -/
theorem glued_metric (hz : ∀ᶠ n in atTop, z n ∈ maximalAtlas I ∞ (M (D.start+n)) ∧
    (z n).source = (hg _).spatialBall (p _) 8 ∩ D.glued n ⁻¹' ball 0 7 ∧
    (z n).target = ball 0 7 ∧ EqOn (z n) (D.glued n) (z n).source) :
    (∀ᶠ n in atTop, beta (metricMatrix (z n) (g (D.start+n))) < ⊤) ∧
    Tendsto (fun n => beta (metricMatrix (z n) (g (D.start+n)))) atTop (𝓝 0) := by
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (D.glued_target z hz)
    (fun _ => zero_le) fun _ => beta_le_target _
  exact ⟨ht.eventually (gt_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤)),ht⟩

end Curvature.Harmonic.EuclideanData
