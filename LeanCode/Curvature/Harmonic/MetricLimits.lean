import Curvature.Harmonic.Subsamples
import Curvature.Harmonic.MetricLimits.Ordered

/-!
# Simultaneous smooth limits in the sampled charts

Part 3, Lemma 17.46 (`st:fd019-2:metric-limits`). Select one sequence
for uniform convergence on all interior balls and all chart labels.
Then the fixed-chart estimates on that very sequence identify the
weak equations and the limit of each derivative array.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Samples

open Sobolev.Ball (region Q)
open Extension.Ball.Density
open FixedChart (MetricField)
open RicciCoordinates (Comparable gauge)

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε : ℝ} {A : Type v}
    (S : Samples hg p r₀ ε A) (a : A)

/-- A single representative on the full ball. All limits use the exact
defining tail of the chart, with index zero at its first threshold. -/
structure MetricLimit (S : Samples hg p r₀ ε A) (a : A) (G : MetricField) : Prop where
  smooth : ContDiffOn ℝ ∞ G (ball 0 (4 * (r₀/10)))
  comparable : Comparable (region 0 (4 * (r₀/10))) (Real.exp ε) G
  equations : ∀ x ∈ ball 0 (4 * (r₀/10)), (∀ k, gauge G k x = 0) ∧
    RicciCoordinates.ricci G x = 0 ∧ Chart.ricci (RicciCoordinates.field G) x = 0
  uniform : ∀ t, 0 < t → t < 4 * (r₀/10) →
    TendstoUniformlyOn (S.matrixTail a) G atTop (ball 0 t)
  ordered : ∀ t, 0 < t → t < 4 * (r₀/10) → ∀ n,
    let v := S.matrixTail a n - G
    OrderedData (region 0 t) 2 2 v (D₁ v) (D₂ v)
  sum : ∀ t, 0 < t → t < 4 * (r₀/10) →
    Tendsto (fun n => let v := S.matrixTail a n - G
      orderedSize (region 0 t) 2 2 v (D₁ v) (D₂ v)) atTop (𝓝 0)
  square : ∀ t, 0 < t → t < 4 * (r₀/10) →
    Tendsto (fun n => let v := S.matrixTail a n - G
      Q (region 0 t) 2 v (D₁ v) (D₂ v)) atTop (𝓝 0)

/-- Extend just the finite prefix, for use as a total sequence in the
diagonal argument. No estimate is requested on this extension. -/
private def available (j : ℕ) : MetricField :=
  if h : S.labels.start a ≤ j then S.matrix a j h else 0

private theorem available_shift {i : ℕ → ℕ} (hi : StrictMono i) (j : ℕ) :
    S.available a (i ((S.subsequence hi).labels.start a + j)) =
      (S.subsequence hi).matrixTail a j := by
  have hj : (S.subsequence hi).labels.start a ≤ (S.subsequence hi).labels.start a + j :=
    Nat.le_add_right _ _
  rw [available, dif_pos (S.start_le_of_subsequence hi hj)]
  rfl

variable [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
    [∀ j, SecondCountableTopology (M j)] {L : ℕ → ℝ}

theorem chart_sequence (hL : Tendsto L atTop atTop)
    (hP : Tendsto (fun j => ricciSize (hg j) ((hg j).spatialBall (p j) (L j))) atTop (𝓝 0)) :
    FixedChart.Sequence 0 (4 * (r₀/10)) ε (S.matrixTail a) := by
  obtain ⟨hs,hc,he,hb⟩ := S.chart_bounds a hL hP
  have hr := S.positive
  exact ⟨by positivity,S.tolerance.1,by linarith [S.tolerance.2],hs,hc,he,
    fun t ht h => (hb t ht h).1,fun t ht h => (hb t ht h).2.2⟩

private theorem restricted_sequence (hL : Tendsto L atTop atTop)
    (hP : Tendsto (fun j => ricciSize (hg j) ((hg j).spatialBall (p j) (L j))) atTop (𝓝 0))
    {i : ℕ → ℕ} (hi : StrictMono i) :
    FixedChart.Sequence 0 (4 * (r₀/10)) ε ((S.subsequence hi).matrixTail a) :=
  (S.subsequence hi).chart_sequence a (hL.comp hi.tendsto_atTop) (hP.comp hi.tendsto_atTop)

/-- Countable selection needs just the uniform convergence clause.
The later derivative estimates are valid on the final subsequence. -/
private theorem uniform_selection (hL : Tendsto L atTop atTop)
    (hP : Tendsto (fun j => ricciSize (hg j) ((hg j).spatialBall (p j) (L j))) atTop (𝓝 0)) :
    ∃ i : ℕ → ℕ, ∃ hi : StrictMono i, ∀ a, ∃ G : MetricField, ∀ t, 0 < t → t < 4 * (r₀/10) →
      TendstoUniformlyOn ((S.subsequence hi).matrixTail a) G atTop (ball 0 t) := by
  letI : Countable A := S.labels.countable
  let P (a : A) (i : ℕ → ℕ) := ∃ G : MetricField, ∀ t, 0 < t → t < 4 * (r₀/10) →
    TendstoUniformlyOn (S.available a ∘ i) G atTop (ball 0 t)
  suffices ∃ i, StrictMono i ∧ ∀ a, P a i by
    obtain ⟨i,hi,h⟩ := this
    refine ⟨i,hi,fun a => ?_⟩
    obtain ⟨G,hG⟩ := h a
    refine ⟨G,fun t ht h => Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_⟩
    obtain ⟨k,hk⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hG t ht h) δ hδ)
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [← S.available_shift a hi n]
    exact hk _ (by omega)
  apply diagonal
  · intro a i hi
    have H := S.restricted_sequence a hL hP hi
    obtain ⟨σ,hσ,G,_,P,T,_,hc⟩ := FixedChart.strong_fixed_chart H
    let N := (S.subsequence hi).labels.start a
    refine ⟨fun n => N + σ n, fun _ _ h => Nat.add_lt_add_left (hσ h) _, G,
      fun t ht h => ?_⟩
    refine (hc t ht h).2.1.congr (.of_forall fun n => ?_)
    exact fun _ _ => congrFun (S.available_shift a hi (σ n)).symm _
  · rintro a i _ ⟨G,hG⟩ k hk
    refine ⟨G,fun t ht h => Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_⟩
    exact hk.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hG t ht h) δ hδ)
  · rintro a i _ n ⟨G,hG⟩
    refine ⟨G,fun t ht h => Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hG t ht h) δ hδ)
    refine eventually_atTop.mpr ⟨n+N,fun j hj => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ j by omega)
    exact hN k (by omega)

/-- A single restriction of the entire sample family works for all labels. -/
theorem metric_limits (hL : Tendsto L atTop atTop)
    (hP : Tendsto (fun j => ricciSize (hg j) ((hg j).spatialBall (p j) (L j))) atTop (𝓝 0)) :
    ∃ i : ℕ → ℕ, ∃ hi : StrictMono i, ∃ G : A → MetricField,
      ∀ a, (S.subsequence hi).MetricLimit a (G a) := by
  obtain ⟨i,hi,h⟩ := S.uniform_selection hL hP
  choose G hG using h
  refine ⟨i,hi,G,fun a => ?_⟩
  have hs := S.restricted_sequence a hL hP hi
  obtain ⟨hw,hc⟩ := hs.limit (hG a)
  obtain ⟨hsm,he⟩ := hw.smooth
  have ht := fun t => hc.classical hs hw (r := t)
  exact ⟨hsm,hw.1,he,hG a,fun t hr h => (ht t hr h).1,fun t hr h => (ht t hr h).2.1,
    fun t hr h => (ht t hr h).2.2⟩

end Curvature.Harmonic.Samples
