import Curvature.Harmonic.Realization.Compact
import Curvature.Harmonic.Realization.Quotient

/-!
# Realization of all chart distances

For `st:fd019-2:realize` every pair of labels has a uniform limit
along one common subsequence. Metric identities only need to hold
on the common defining tail of the finitely many labels involved.
-/

open Filter Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

universe u v w
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}

namespace Samples

variable [∀ j, T2Space (M j)] (S : Samples hg p r₀ ε A)

/-- Uniform limits of all the pair distances determine a metric space
covered by the limit charts. Its universe is the universe of the labels. -/
theorem realize_of_limits (d : A → A → X × X → ℝ)
    (hd : ∀ a b, TendstoUniformlyOn (S.pair a b) (d a b) atTop
      (ball 0 (2 * (r₀/10)) ×ˢ ball 0 (2 * (r₀/10)))) :
    ∃ (Y : Type v) (_ : MetricSpace Y), Nonempty (Realization S Y) := by
  let D := ball (0 : X) (2 * (r₀/10))
  have ht (a b : A) (y : X) (hy : y ∈ D) (z : X) (hz : z ∈ D) :
      Tendsto (fun j => S.pair a b j (y,z)) atTop (𝓝 (d a b (y,z))) :=
    (hd a b).tendsto_at (x := (y,z)) ⟨hy,hz⟩
  have h₀ (a) (x : X) (hx : x ∈ D) : d a a (x,x) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (ht a a x hx x hx) tendsto_const_nhds ?_
    filter_upwards [eventually_ge_atTop (S.labels.start a)] with j hj
    letI := (hg j).metric
    rw [S.pair_eq hj hj, ← (hg j).metric_dist, dist_self]
  have hs (a b) (x : X) (hx : x ∈ D) (y : X) (hy : y ∈ D) :
      d a b (x,y) = d b a (y,x) := by
    refine tendsto_nhds_unique_of_eventuallyEq (ht a b x hx y hy) (ht b a y hy x hx) ?_
    filter_upwards [eventually_ge_atTop (S.labels.start a),
      eventually_ge_atTop (S.labels.start b)] with j ha hb
    letI := (hg j).metric
    rw [S.pair_eq ha hb, S.pair_eq hb ha, ← (hg j).metric_dist, ← (hg j).metric_dist, dist_comm]
  have htri (a b c) (x : X) (hx : x ∈ D) (y : X) (hy : y ∈ D) (z : X) (hz : z ∈ D) :
      d a c (x,z) ≤ d a b (x,y) + d b c (y,z) := by
    refine le_of_tendsto_of_tendsto (ht a c x hx z hz)
      ((ht a b x hx y hy).add (ht b c y hy z hz)) ?_
    filter_upwards [eventually_ge_atTop (S.labels.start a), eventually_ge_atTop (S.labels.start b),
      eventually_ge_atTop (S.labels.start c)] with j ha hb hc
    letI := (hg j).metric
    rw [S.pair_eq ha hc, S.pair_eq ha hb, S.pair_eq hb hc,
      ← (hg j).metric_dist, ← (hg j).metric_dist, ← (hg j).metric_dist]
    exact dist_triangle _ _ _
  obtain ⟨Y,hY,F,hcov,he⟩ :=
    Realization.quotient (by linarith [S.positive] : 0 < 2 * (r₀/10)) d h₀ hs htri
  refine ⟨Y,hY,⟨⟨F,?_,hcov,?_⟩⟩⟩
  · intro a y hy z hz
    rw [he a a y hy z hz]
    have hb := ht a a y hy z hz
    constructor
    · refine ge_of_tendsto hb ?_
      filter_upwards [eventually_ge_atTop (S.labels.start a)] with j hj
      rw [S.pair_eq hj hj]
      exact (S.bilip a j hj hy hz).1
    · refine le_of_tendsto hb ?_
      filter_upwards [eventually_ge_atTop (S.labels.start a)] with j hj
      rw [S.pair_eq hj hj]
      exact (S.bilip a j hj hy hz).2
  · exact fun a b => (hd a b).congr_right fun yz hyz => (he a b _ hyz.1 _ hyz.2).symm

/-- `st:fd019-2:realize`. The restricted family retains every chart at
the first index reaching its original threshold. -/
theorem realize :
    ∃ (i : ℕ → ℕ) (hi : StrictMono i) (Y : Type v) (_ : MetricSpace Y),
      Nonempty (Realization (S.subsequence hi) Y) := by
  obtain ⟨i,hi,d,hd⟩ := S.pair_limits
  refine ⟨i,hi,(S.subsequence hi).realize_of_limits d fun a b => ?_⟩
  rw [S.subsequence_pair hi]
  exact hd a b

end Samples
end Curvature.Harmonic
