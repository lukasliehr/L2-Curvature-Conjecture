import Curvature.Harmonic.GluedMetric.Error.Local
import Curvature.Harmonic.GluedMetric.Inverse
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# Metric errors on the comparison patches

Lemma 17.60 (`st:fd019-3:glued-metric`), first half. All estimates are
on the fixed patch chosen before the sequence index. Its closure is
compactly contained in the common coordinate ball. This also handles
an empty patch without changing the order of the quantifiers.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.EuclideanData

open GluedMetric MetricChange
local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {ε s : ℝ} {A : Type v} [Fintype A]
    (D : EuclideanData hg p ε 1 s A) (a : A)

omit [∀ j, T2Space (M j)] in
private theorem patch_compact : IsCompact (closure (D.patch a)) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    ((D.patch_closure a).trans ball_subset_closedBall)

omit [∀ j, T2Space (M j)] in
private theorem patch_volume : volume (D.patch a) < ⊤ :=
  (measure_mono (D.patch_subset a)).trans_lt measure_ball_lt_top

omit [∀ j, T2Space (M j)] in
private theorem chart_regular (n : ℕ) :
    ContDiffOn ℝ ∞ (metricMatrix (D.χ a n) (g (D.start+n))) (ball 0 (2*s)) := by
  rw [← D.target a n]
  exact smooth_metricMatrix (hg _) (D.atlas a n)

omit [∀ j, T2Space (M j)] in
private theorem limiting_regular : ContDiffOn ℝ ∞ (D.h a) (ball 0 (2*s)) := by
  rw [← D.source a]
  exact D.regular a

private theorem patch_jacobian :
    FieldLimit (D.patch a) ⊤ (fun n => jac (D.localMap a n)) (jac (D.h a)) :=
  jacobian_limit (D.patch_open a) isOpen_ball (D.patch_compact a) (D.patch_closure a)
    (D.localMap_smooth a) (D.limiting_regular a) (D.localMap_mixed a)

/-- Uniform size and invertibility for the metric change on this patch. -/
theorem metric_data :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop,
      Data (D.patch a) (D.localMap a n) (metricMatrix (D.χ a n) (g (D.start+n))) K :=
  data_on_patch (D.patch_open a) (D.patch_volume a)
    (fun n => (D.localMap_smooth a n).mono (D.patch_subset a))
    (fun n => (D.chart_regular a n).mono (D.patch_subset a))
    (D.patch_jacobian a) (D.patch_inverse a)

/-- The weighted first derivative and the two other terms making up the
error size tend to zero in the norms of the metric-change lemma. -/
theorem metric_error :
    Tendsto (fun n => errorSize (D.patch a)
      (error (metricMatrix (D.χ a n) (g (D.start+n))) (D.localMap a n))
      (D.localMap a n)) atTop (𝓝 0) :=
  error_on_patch (D.patch_open a) (D.patch_volume a)
    (fun n => (D.localMap_smooth a n).mono (D.patch_subset a))
    ((D.limiting_regular a).mono (D.patch_subset a))
    (fun n => (D.chart_regular a n).mono (D.patch_subset a)) (D.patch_jacobian a)
    (restrict_metric (D.patch_open a) (D.patch_compact a) (D.patch_closure a)
      (D.chart_regular a) (smooth_gram isOpen_ball (D.limiting_regular a)) (D.metric a))

end Curvature.Harmonic.EuclideanData
