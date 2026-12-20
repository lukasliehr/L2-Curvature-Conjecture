import Curvature.Harmonic.Realization.Basic
import Curvature.Harmonic.OpenCover.Prelimit

/-!
# Open limit charts and compact pointed balls

`st:fd019-2:open-cover`. Uniform convergence on any finite collection
of chart pairs places a limit point in a closed union of compact images.
This also handles changing sample labels at a fixed level.
-/

open Filter Metric Set Manifold
open scoped ENNReal NNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

universe u v w
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, ConnectedSpace (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} {S : Samples hg p r₀ ε A}
    {Y : Type w} [MetricSpace Y]

namespace Realization

variable (R : Realization S Y)

theorem continuousOn (a : A) : ContinuousOn (R.F a) (ball 0 (2*(r₀/10))) :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨Real.sqrt (Real.exp ε),Real.sqrt_nonneg _⟩)
    (fun y hy z hz => (R.bilip a y hy z hz).2)).continuousOn

theorem injOn (a : A) : InjOn (R.F a) (ball 0 (2*(r₀/10))) := by
  intro y hy z hz he
  have hd := (R.bilip a y hy z hz).1
  rw [he,dist_self,div_le_iff₀ (by positivity),zero_mul] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

private theorem compact_images (s : Finset A) {K : Set X} (hk : IsCompact K)
    (hsub : K ⊆ ball 0 (2*(r₀/10))) : IsCompact (⋃ a ∈ s, R.F a '' K) :=
  s.isCompact_biUnion fun a _ => hk.image_of_continuousOn ((R.continuousOn a).mono hsub)

/-- The label and coordinate of each sample lift can both vary with j. -/
private theorem mem_images (s : Finset A) {K : Set X} (hk : IsCompact K)
    (hsub : K ⊆ ball 0 (2*(r₀/10))) (b : A) {u : X} (hu : u ∈ ball 0 (2*(r₀/10)))
    (h : ∀ᶠ j in atTop, ∃ a ∈ s, ∃ w ∈ K, S.pair a b j (w,u) = 0) :
    R.F b u ∈ ⋃ a ∈ s, R.F a '' K := by
  rw [← (R.compact_images s hk hsub).isClosed.closure_eq,Metric.mem_closure_iff]
  intro δ hδ
  have ht : ∀ᶠ j in atTop, ∀ a ∈ s, ∀ w ∈ K,
      dist (dist (R.F a w) (R.F b u)) (S.pair a b j (w,u)) < δ := by
    refine s.eventually_all.mpr fun a _ => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (R.uniform a b) δ hδ] with j hj
    exact fun w hw => hj (w,u) ⟨hsub hw,hu⟩
  obtain ⟨j,⟨a,ha,w,hw,he⟩,hj⟩ := (h.and ht).exists
  refine ⟨_,mem_iUnion₂.mpr ⟨a,ha,w,hw,rfl⟩,?_⟩
  have hd := hj a ha w hw
  rwa [he,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_comm] at hd

variable [∀ j, T2Space (M j)]

private theorem pair_zero {a b : A} {j : ℕ} (ha : S.labels.start a ≤ j)
    (hb : S.labels.start b ≤ j) {w u : X}
    (he : (S.chart a j ha).symm w = (S.chart b j hb).symm u) :
    S.pair a b j (w,u) = 0 := by
  rw [S.pair_eq ha hb,he]
  letI := (hg j).metric
  exact dist_self ((S.chart b j hb).symm u)

theorem open_image (a : A) {y : X} (hy : y ∈ ball 0 (2*(r₀/10))) {σ : ℝ}
    (hσ : 0 < σ) (hs : σ ≤ 2*(r₀/10) - ‖y‖) :
    ball (R.F a y) (σ / (4 * Real.sqrt (Real.exp ε))) ⊆
      R.F a '' Metric.closedBall y (σ/2) := by
  intro z hz
  obtain ⟨b,u,hu,rfl⟩ := R.cover z
  have hsub : Metric.closedBall y (σ/2) ⊆ ball 0 (2*(r₀/10)) :=
    closedBall_subset_ball' (by rw [dist_zero_right]; linarith)
  have hd : dist (R.F a y) (R.F b u) < σ / 2 / Real.sqrt (Real.exp ε) := by
    apply (mem_ball'.mp hz).trans
    rw [div_div σ 2]
    exact div_lt_div_of_pos_left hσ (by positivity)
      (by linarith [Real.sqrt_pos.mpr (Real.exp_pos ε)])
  have ht := (R.pair_tendsto a b hy hu).eventually (gt_mem_nhds hd)
  have h : ∀ᶠ j in atTop, ∃ a' ∈ ({a} : Finset A),
      ∃ w ∈ Metric.closedBall y (σ/2), S.pair a' b j (w,u) = 0 := by
    filter_upwards [ht,eventually_ge_atTop (S.labels.start a),
      eventually_ge_atTop (S.labels.start b)] with j hj ha hb
    rw [S.pair_eq ha hb] at hj
    have hm := S.margin a j ha (S.two_subset_four (ball_subset_closedBall hy))
      (σ := σ/2) (by linarith [S.positive])
    rw [(hg j).spatialBall_connected] at hm
    obtain ⟨w,hw,he⟩ := hm (show (S.chart b j hb).symm u ∈ _ from hj)
    exact ⟨a,Finset.mem_singleton_self _,w,ball_subset_closedBall hw,pair_zero ha hb he⟩
  simpa using R.mem_images {a} (isCompact_closedBall _ _) hsub b hu h

theorem isOpen_image (a : A) : IsOpen (R.F a '' ball 0 (2*(r₀/10))) := by
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨y,hy,rfl⟩
  have hs := sub_pos.mpr (mem_ball_zero_iff.mp hy)
  refine ⟨_,div_pos hs (by positivity),(R.open_image a hy hs le_rfl).trans (image_mono ?_)⟩
  exact closedBall_subset_ball' (by rw [dist_zero_right]; linarith)

/-- The original ambient map is kept as the forward function. -/
def chart (a : A) : OpenPartialHomeomorph X Y :=
  let e := (R.injOn a).toPartialEquiv (R.F a) (ball 0 (2*(r₀/10)))
  { toPartialEquiv := e
    open_source := isOpen_ball
    open_target := R.isOpen_image a
    continuousOn_toFun := R.continuousOn a
    continuousOn_invFun := by
      have hq : 0 < 2 * Real.sqrt (Real.exp ε) := by positivity
      refine (LipschitzOnWith.of_dist_le_mul (K := ⟨_,hq.le⟩) ?_).continuousOn
      intro x hx z hz
      have h := (R.bilip a _ (e.map_target hx) _ (e.map_target hz)).1
      change dist (e.symm x) (e.symm z) / _ ≤ dist (e (e.symm x)) (e (e.symm z)) at h
      rw [e.right_inv hx,e.right_inv hz,div_le_iff₀ hq,mul_comm] at h
      exact h }

@[simp] theorem chart_source (a : A) : (R.chart a).source = ball 0 (2*(r₀/10)) := rfl

@[simp] theorem chart_target (a : A) : (R.chart a).target = R.F a '' ball 0 (2*(r₀/10)) := rfl

@[simp] theorem chart_apply (a : A) (y : X) : R.chart a y = R.F a y := rfl

theorem finite_cover {r : ℝ} (n : ℕ) (hr : r < n+1) :
    Metric.closedBall R.pX r ⊆ ⋃ a ∈ S.labels.level n,
      R.F a '' Metric.closedBall 0 ((r₀/10)/4) := by
  intro z hz
  obtain ⟨b,u,hu,rfl⟩ := R.cover z
  have h₀ : (0 : X) ∈ ball 0 (2*(r₀/10)) := mem_ball_self (by linarith [S.positive])
  have hd : dist (R.F S.labels.base 0) (R.F b u) < n+1 :=
    (Metric.mem_closedBall'.mp hz).trans_lt hr
  have ht := (R.pair_tendsto S.labels.base b h₀ hu).eventually (gt_mem_nhds hd)
  refine R.mem_images _ (isCompact_closedBall _ _) (closedBall_subset_ball
    (by linarith [S.positive])) b hu ?_
  filter_upwards [ht,eventually_ge_atTop (S.labels.threshold n),
    eventually_ge_atTop (S.labels.start b)] with j hdist hj hb
  have hbase := (S.labels.start_le (S.labels.nested (Nat.zero_le n) S.labels.first)).trans hj
  rw [S.pair_eq hbase hb,S.symm_zero,S.base] at hdist
  have hz' : (S.chart b j hb).symm u ∈ (hg j).spatialBall (p j) (n+1) := by
    rw [(hg j).spatialBall_connected]
    exact hdist
  obtain ⟨a,ha,w,hw,he⟩ := S.cover_small n j hj hz'
  exact ⟨a,ha,w,ball_subset_closedBall hw,pair_zero _ hb he⟩

/-- The same argument includes the zero-radius and empty balls. -/
theorem compact_closedBall (r : ℝ) : IsCompact (Metric.closedBall R.pX r) := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have hc := R.compact_images (S.labels.level n) (isCompact_closedBall (0 : X) ((r₀/10)/4))
    (closedBall_subset_ball (by linarith [S.positive]))
  exact hc.of_isClosed_subset isClosed_closedBall (R.finite_cover n (by linarith))

end Realization
end Curvature.Harmonic
