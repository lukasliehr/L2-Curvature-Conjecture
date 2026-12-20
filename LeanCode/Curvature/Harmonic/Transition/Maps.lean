import Curvature.Harmonic.Transition.Maps.Harmonic
import Curvature.Harmonic.Realization.Error

/-!
# Sample transitions on the full limit overlap

Step 1 of `st:fd019-2:atlas`. The two limit images coincide above
an overlap point. Uniform control of the corresponding pair distance
puts the sample point in the second chart with a common buffer on one
tail. The same argument with arbitrarily small buffers gives uniform
convergence, without any information about derivative convergence.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField)

universe u v
local notation "I" => 𝓘(ℝ, X)

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v} {S : Samples hg p r₀ ε A}

/-- Before passing to a common domain, the sample bounds and equation
already hold on each actual chart overlap. -/
theorem pre_properties (S : Samples hg p r₀ ε A) (a b : A) (n : ℕ) :
    ContDiffOn ℝ ∞ (pre S a b n) (pre S a b n).source ∧
    ∀ x ∈ (pre S a b n).source, ‖fderiv ℝ (pre S a b n) x‖ ≤ Real.exp ε ∧
      Equation (matrix S a b n) (pre S a b n) x := by
  have ha := S.harmonic a _ (start_left S a b n)
  have hb := S.harmonic b _ (start_right S a b n)
  exact between_charts (hg _) (Real.one_le_exp S.tolerance.1.le) ha.atlas hb.atlas
    ha.harmonic hb.harmonic ha.exp_comparison hb.exp_comparison

namespace Charts

variable [∀ j, ConnectedSpace (M j)] [∀ j, T2Space (M j)]
    {R : Realization S X} {χ : A → OpenPartialHomeomorph X X} {G : A → MetricField}
    (h : Charts R χ G)
include h

theorem close (a b : A) {η : ℝ} (hη : 0 < η) (hs : η ≤ r₀/10) :
    ∀ᶠ n in atTop, ∀ y ∈ D χ a b, y ∈ (pre S a b n).source ∧
      pre S a b n y ∈ ball 0 (3*(r₀/10)) ∧ dist (T χ a b y) (pre S a b n y) < η := by
  have ht := (R.error_tendsto b a).comp (index_tendsto S a b)
  filter_upwards [ht.eventually (gt_mem_nhds
    (by positivity : 0 < η / Real.sqrt (Real.exp ε)))] with n hn
  intro y hy
  let j := index S a b n
  have ha := start_left S a b n
  have hb := start_right S a b n
  have hy₀ := h.domain a b hy
  have hz := h.mapsTo a b hy
  have he : R.F b (T χ a b y) = R.F a y :=
    (h.agree b hz).trans (((χ b).right_inv hy.2).trans (h.agree a hy₀).symm)
  have hd := (R.le_error b a j hz hy₀).trans_lt hn
  rw [he,dist_self,sub_zero,abs_of_nonneg (S.pair_nonneg _ _ _ _),S.pair_eq hb ha] at hd
  have hnorm := mem_ball_zero_iff.mp hz
  have hm := S.margin b j hb (S.two_subset_four (ball_subset_closedBall hz))
    (σ := η) (by linarith)
  rw [(hg j).spatialBall_connected] at hm
  obtain ⟨w,hw,hw'⟩ := hm (show (S.chart a j ha).symm y ∈ _ from hd)
  have hw₃ : w ∈ ball 0 (3*(r₀/10)) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith) hw
  have hw'₄ := S.buffer b j hb (ball_subset_ball (by linarith [S.positive]) hw₃)
  have hpre : pre S a b n y = w := by
    change S.chart b j hb ((S.chart a j ha).symm y) = w
    rw [← hw',(S.chart b j hb).right_inv hw'₄]
  refine ⟨⟨S.buffer a j ha (S.two_subset_four (ball_subset_closedBall hy₀)),?_⟩,?_⟩
  · change (S.chart a j ha).symm y ∈ (S.chart b j hb).source
    rw [← hw']
    exact (S.chart b j hb).map_target hw'₄
  · rw [hpre]
    exact ⟨hw₃,mem_ball'.mp hw⟩

theorem uniform (a b : A) :
    TendstoUniformlyOn (fun n => ⇑(pre S a b n)) (T χ a b) atTop (D χ a b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  have hη := lt_min hδ (by linarith [S.positive] : 0 < r₀/10)
  filter_upwards [h.close a b hη (min_le_right _ _)] with n hn
  exact fun y hy => (hn y hy).2.2.trans_le (min_le_left _ _)

theorem eventually (a b : A) :
    ∀ᶠ n in atTop, D χ a b ⊆ (pre S a b n).source ∧
      MapsTo (pre S a b n) (D χ a b) (ball 0 (3*(r₀/10))) ∧
      ContDiffOn ℝ ∞ (pre S a b n) (D χ a b) ∧
      (∀ x ∈ D χ a b, ‖fderiv ℝ (pre S a b n) x‖ ≤ Real.exp ε) ∧
      ∀ x ∈ D χ a b, Equation (matrix S a b n) (pre S a b n) x := by
  filter_upwards [h.close a b (by linarith [S.positive]) le_rfl] with n hn
  have hs : D χ a b ⊆ (pre S a b n).source := fun y hy => (hn y hy).1
  obtain ⟨hc,hd⟩ := pre_properties S a b n
  exact ⟨hs,fun y hy => (hn y hy).2.1,hc.mono hs,fun x hx => (hd x (hs hx)).1,
    fun x hx => (hd x (hs hx)).2⟩

end Charts
end Curvature.Harmonic.Transition
