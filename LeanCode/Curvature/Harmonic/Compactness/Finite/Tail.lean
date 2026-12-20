import Curvature.Harmonic.Approximation
import Curvature.Harmonic.MetricLimits
import Curvature.Harmonic.LimitCutoffs

/-!
# Restriction and reindexing at a common threshold

For `sc:harmonic:compactness-theorem`, restrict the sample chart
parametrizations to the ball of radius 2s. The chart functions and
the smaller zero-extended tests stay unchanged. Move the one-chart
metric limits and two-chart test limits to the same tail.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Compactness
open Approximation Transition
open Sobolev.Ball (region)
open Extension.Ball.Density (D₁ D₂ D₁_germ D₂_germ orderedSize)

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] {g : ∀ j, BilinearField I (M j)}
    {hg : ∀ j, IsRiemannian I (g j)} {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}
    (S : Samples hg p r₀ ε A) (a : A) (j : ℕ) (h : S.labels.start a ≤ j)

/-- Coordinates on the open image of the smaller parameter ball. -/
def smallChart : OpenPartialHomeomorph (M j) X :=
  ((S.chart a j h).symm.restrOpen (ball 0 (2*(r₀/10))) isOpen_ball).symm

theorem smallChart_atlas : smallChart S a j h ∈ maximalAtlas I ∞ (M j) := by
  apply (mem_maximalAtlas_iff_contMDiffOn _).mpr
  have ha := (S.harmonic a j h).atlas
  exact ⟨(contMDiffOn_of_mem_maximalAtlas ha).mono (fun _ hx => hx.1),
    (contMDiffOn_symm_of_mem_maximalAtlas ha).mono (fun _ hx => hx.1)⟩

theorem smallChart_target : (smallChart S a j h).target = ball 0 (2*(r₀/10)) :=
  inter_eq_right.mpr ((ball_subset_closedBall.trans S.two_subset_four).trans (S.buffer a j h))

theorem smallChart_comparison : Comparison (g j) (smallChart S a j h) (Real.exp ε) :=
  fun _ hy => (S.harmonic a j h).exp_comparison _ hy.1

theorem smallChart_matrix :
    metricMatrix (smallChart S a j h) (g j) = S.matrix a j h := rfl

theorem smallChart_extend (φ : X → ℝ) :
    extend (smallChart S a j h) (r₀/10) φ = extend (S.chart a j h) (r₀/10) φ := rfl

private theorem same_matrix {i j : ℕ} (e : i = j)
    (hi : S.labels.start a ≤ i) (hj : S.labels.start a ≤ j) :
    S.matrix a i hi = S.matrix a j hj := by
  subst j
  rfl

private theorem same_test (b : A) (φ : X → ℝ) {i j : ℕ} (e : i = j)
    (hi : S.labels.start a ≤ i) (hi' : S.labels.start b ≤ i)
    (hj : S.labels.start a ≤ j) (hj' : S.labels.start b ≤ j) :
    extend (S.chart b i hi') (r₀/10) φ ∘ (S.chart a i hi).symm =
      extend (smallChart S b j hj') (r₀/10) φ ∘ (smallChart S a j hj).symm := by
  subst j
  rfl

private theorem metric_congr {f u v : FixedChart.MetricField} {s : ℝ}
    (he : EqOn u v (ball 0 (2*s))) :
    orderedSize (region 0 (2*s)) 2 2 (f-u) (D₁ (f-u)) (D₂ (f-u)) =
      orderedSize (region 0 (2*s)) 2 2 (f-v) (D₁ (f-v)) (D₂ (f-v)) := by
  let μ := FixedChart.measure 0 (2*s)
  have he' : ∀ᵐ x ∂μ, f-u =ᶠ[𝓝 x] f-v := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact EventuallyEq.rfl.sub (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  have h₀ : f-u =ᵐ[μ] f-v := he'.mono fun _ h => h.eq_of_nhds
  have h₁ : D₁ (f-u) =ᵐ[μ] D₁ (f-v) := he'.mono fun _ h => D₁_germ h
  have h₂ : D₂ (f-u) =ᵐ[μ] D₂ (f-v) := he'.mono fun _ h => D₂_germ h
  simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (eLpNorm_congr_ae h₀) (eLpNorm_congr_ae h₁))
    (eLpNorm_congr_ae h₂)

variable {S a} [∀ j, ConnectedSpace (M j)]
    {R : Realization S X} {χ : A → OpenPartialHomeomorph X X} {G : A → FixedChart.MetricField}
    {k : ℕ} (hχ : Charts R χ G)

private theorem add_shift (N : ℕ) : Tendsto (fun n => N+n) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) tendsto_id

include hχ in
theorem tail_metric (ha : S.labels.start a ≤ k) (hm : S.MetricLimit a (G a)) :
    MetricConvergence (r₀/10) (fun n => metricMatrix
      (smallChart S a (k+n) (ha.trans (Nat.le_add_right k n))) (g (k+n)))
      (euclideanMetric (χ a)) := by
  have hp : 0 < 2*(r₀/10) := by linarith [S.positive]
  have hr : 2*(r₀/10) < 4*(r₀/10) := by linarith [S.positive]
  have he : EqOn (G a) (euclideanMetric (χ a)) (ball 0 (2*(r₀/10))) :=
    fun x hx => (euclideanMetric_eq (hχ.pullback a x hx)).symm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ha
  have hseq (n : ℕ) : metricMatrix (smallChart S a (S.labels.start a + d + n)
      (ha.trans (Nat.le_add_right _ _))) (g (S.labels.start a + d + n)) =
      S.matrixTail a (d+n) := by
    exact same_matrix S a (Nat.add_assoc _ _ _) _ _
  constructor
  · have ht := (hm.uniform _ hp hr).seq_tendstoUniformlyOn _ (add_shift d)
    exact (ht.congr_right he).congr (.of_forall fun n _ _ => congrFun (hseq n).symm _)
  · refine ((hm.sum _ hp hr).comp (add_shift d)).congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [hseq]
    exact metric_congr he

variable [∀ j, T2Space (M j)] {b : A}

include hχ in
theorem tail_tests (ha : S.labels.start a ≤ k) (hb : S.labels.start b ≤ k)
    (ht : LimitCutoffs.Transitions S χ a b)
    {O : Set X} (hO : closure O ⊆ ball 0 (2*(r₀/10))) {φ : X → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ ball 0 (r₀/10)) :
    Mixed O (fun n => extend (smallChart S b (k+n) (hb.trans (Nat.le_add_right k n))) (r₀/10) φ ∘
      (smallChart S a (k+n) (ha.trans (Nat.le_add_right k n))).symm)
      (extend (χ b).symm (r₀/10) φ ∘ χ a) := by
  have hc (l : A) : (χ l).symm ∈ maximalAtlas I ∞ X := by
    have hh := hχ.smooth l
    rw [← hχ.source l] at hh
    exact (χ l).symm.mem_maximalAtlas_of_contMDiffOn (hχ.inverse l).contMDiffOn hh.contMDiffOn
  have hm := R.cutoffs_mixed hχ.source hχ.agree hc ht hφ hk hs hO
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (max_le ha hb)
  refine Eq.mp ?_ (hm.reindex (add_shift d))
  apply congrArg (fun f => Mixed O f (extend (χ b).symm (r₀/10) φ ∘ χ a))
  funext n
  exact same_test S a b φ (Nat.add_assoc _ _ _).symm (start_left S a b (d+n))
    (start_right S a b (d+n)) _ _

end Curvature.Harmonic.Compactness
