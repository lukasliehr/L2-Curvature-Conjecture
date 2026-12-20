import Curvature.Harmonic.Flatten.Distance.Bounds
import Curvature.Harmonic.Flatten.Comparison
import Curvature.Harmonic.Realization.Basic

/-!
# Distances in a flat chart of the limit

For `st:fd019-2:chart-lengths`, use the flattening as an additional
coordinate change on every sampled manifold. On a fixed inner ball
the sharp distance comparison holds for every positive tolerance
eventually. The two limits yield exact equality for the realization.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Realization

open Flatten
open RicciCoordinates (Comparable Mat)
open Sobolev.Ball (region)

universe u v w
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}
    {S : Samples hg p r₀ ε A} {Y : Type w} [MetricSpace Y] (R : Realization S Y) (a : A)
    {G : X → Mat 3} {y₀ y z : X} {r : ℝ} {φ : OpenPartialHomeomorph X X}

/-- The metric comparison is needed only on the source of the flattening.
The limit metric need not be given on any larger ball. -/
theorem flat_distance (hG : Comparable (region 0 (2*(r₀/10))) (Real.exp ε) G)
    (ht : TendstoUniformlyOn (S.matrixTail a) G atTop (ball 0 (2*(r₀/10))))
    (hf : IsFlatChart G (ball 0 (2*(r₀/10))) y₀ r φ)
    (hy : y ∈ φ.source) (hz : z ∈ φ.source)
    (hy' : φ y ∈ ball 0 (r/4)) (hz' : φ z ∈ ball 0 (r/4)) :
    dist (R.F a y) (R.F a z) = dist (φ y) (φ z) := by
  let i := fun n => S.labels.start a + n
  have hi : StrictMono i := fun _ _ h => Nat.add_lt_add_left h _
  have hlim := (R.pair_tendsto a a (hf.source hy) (hf.source hz)).comp hi.tendsto_atTop
  refine exact_of_comparison (Q := Real.exp ε) fun δ hδ => ?_
  let B := Real.sqrt (1 + Real.exp ε * δ)
  have he : ∀ᶠ n in atTop, dist (φ y) (φ z) / B ≤ S.pair a a (i n) (y,z) ∧
      S.pair a a (i n) (y,z) ≤ B * dist (φ y) (φ z) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ hδ] with n hn
    have ha : S.labels.start a ≤ i n := Nat.le_add_right _ _
    let χ := S.chart a (i n) ha
    have hχ := S.harmonic a (i n) ha
    have hu : ball 0 (2*(r₀/10)) ⊆ χ.target :=
      (ball_subset_closedBall.trans S.two_subset_four).trans (S.buffer a (i n) ha)
    have hd (x) (hx : x ∈ ball (0:X) (2*(r₀/10))) : ‖metricMatrix χ (g (i n)) x - G x‖ ≤ δ := by
      rw [← dist_eq_norm, dist_comm]
      exact (hn x hx).le
    have hc : Comparison (g (i n)) (χ.trans φ) (1 + Real.exp ε * δ) :=
      hf.comparison hχ.atlas hu (Real.exp_pos ε) hδ.le
        (fun x hx v => (hG.bounds x hx v).1)
        (fun x hx v => (hχ.exp_comparison x (hu hx) v).1) hd
    have hb := quarter_distance (hg (i n)) (hf.trans_atlas hχ.atlas) (by positivity)
      hc (hf.trans_target hu) hy' hz'
    rw [S.pair_eq ha ha]
    simpa only [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
      φ.left_inv hy, φ.left_inv hz] using! hb
  exact ⟨ge_of_tendsto hlim (he.mono fun _ h => h.1), le_of_tendsto hlim (he.mono fun _ h => h.2)⟩

end Curvature.Harmonic.Realization
