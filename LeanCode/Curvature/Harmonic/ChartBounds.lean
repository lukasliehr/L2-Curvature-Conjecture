import Curvature.Harmonic.Samples
import Curvature.Harmonic.ChartBounds.Ordered
import Curvature.Harmonic.ChartBounds.Integral

/-!
# Bounds for a fixed sampled chart

Part 3, Lemma 17.45 (`st:fd019-2:chart-bounds`). For a label we start
at its first defining index. The geometry is used on the original
manifold at each index, and the estimates concern the same fixed
coordinate ball throughout the sequence.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Samples

open Sobolev.Ball (region)
open FixedChart (MetricField BoundedH₂ measure)

local notation "I" => 𝓘(ℝ, X)
universe u v

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)]
    {g : ∀ j, BilinearField I (M j)} {hg : ∀ j, IsRiemannian I (g j)}
    {p : ∀ j, M j} {r₀ ε t : ℝ} {A : Type v}
    (S : Samples hg p r₀ ε A) (a : A)

/-- Matrix of the pulled-back form `G` at a defining index. -/
def matrix (j : ℕ) (h : S.labels.start a ≤ j) : MetricField :=
  metricMatrix (S.chart a j h) (g j)

theorem matrix_apply (j : ℕ) (h : S.labels.start a ≤ j) (y : X) (k l : Fin 3) :
    S.matrix a j h y k l = S.G a j h y (Sobolev.axis k) (Sobolev.axis l) := rfl

/-- Index zero is the first available chart. -/
def matrixTail (n : ℕ) : MetricField :=
  S.matrix a (S.labels.start a + n) (Nat.le_add_right _ _)

theorem matrix_properties (j : ℕ) (h : S.labels.start a ≤ j) :
    let G := S.matrix a j h
    let R := 4 * (r₀/10)
    ContDiffOn ℝ ∞ G (ball 0 R) ∧
      RicciCoordinates.Comparable (region 0 R) (Real.exp ε) G ∧
      ∀ y ∈ ball 0 R, ∀ k, RicciCoordinates.gauge G k y = 0 := by
  intro G R
  have hh := S.harmonic a j h
  have hi := S.buffer a j h
  have hs := (smooth_metricMatrix (hg j) hh.atlas).mono hi
  refine ⟨hs, ⟨Real.one_le_exp S.tolerance.1.le, hs.continuousOn,
    fun _ hy => (coordinate_metric (hg j) hh.atlas).symm (hi hy), ?_⟩, ?_⟩
  · intro y hy v
    unfold G matrix
    rw [metric_quadratic]
    exact hh.exp_comparison y (hi hy) v
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (S.chart a j h).surjOn (hi hy)
    exact gauge_zero (hg j) hh.atlas hx hh.harmonic

theorem boundedH₂ (ht : 0 < t) (htR : t < 4 * (r₀/10)) :
    BoundedH₂ 0 t (S.matrixTail a) := by
  have hb (n : ℕ) := (S.harmonic a (S.labels.start a + n) (Nat.le_add_right _ _)).ordered_bound
    (S.buffer a _ _) ht htR
  exact ⟨fun n => (hb n).1, _, ENNReal.ofReal_lt_top, fun n => (hb n).2⟩

/-- Even before the large intrinsic balls contain this chart, its
coordinate Ricci norm is finite on each smaller ball. -/
theorem ricci_mem (j : ℕ) (h : S.labels.start a ≤ j) (htR : t < 4 * (r₀/10)) :
    MemLp (RicciCoordinates.ricci (S.matrix a j h)) 2 (measure 0 t) := by
  obtain ⟨hs,hc,_⟩ := S.matrix_properties a j h
  exact FixedChart.ricci_mem hc hs htR

theorem source_subset (j : ℕ) (h : S.labels.start a ≤ j) {L : ℝ}
    (hL : (S.labels.firstLevel a : ℝ) + 1 + r₀/2 ≤ L) :
    (S.chart a j h).source ⊆ (hg j).spatialBall (p j) L := by
  have he := S.inside (S.labels.firstLevel a) j h a (S.labels.at_first a)
  have hr := S.positive
  rw [(S.harmonic a j h).source]
  intro z hz
  refine ((hg j).edist_triangle (p j) (S.point a j h) z).trans_lt
    ((ENNReal.add_lt_add he hz).trans_le ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hL

variable [∀ j, MeasurableSpace (M j)] [∀ j, BorelSpace (M j)]
    [∀ j, SecondCountableTopology (M j)] {L : ℕ → ℝ}

/-- The estimate holds along any cofinal reindexing in the defining tail. -/
theorem ricci_tendsto (hL : Tendsto L atTop atTop)
    (hP : Tendsto (fun j => ricciSize (hg j) ((hg j).spatialBall (p j) (L j))) atTop (𝓝 0))
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) (ha : ∀ n, S.labels.start a ≤ i n)
    (htR : t < 4 * (r₀/10)) :
    Tendsto (fun n => eLpNorm (RicciCoordinates.ricci (S.matrix a (i n) (ha n))) 2
      (measure 0 t)) atTop (𝓝 0) := by
  let C := ENNReal.ofReal (Real.exp ε ^ (7/4:ℝ))
  have hb := ENNReal.Tendsto.const_mul (a := C) (hP.comp hi) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [(hL.comp hi).eventually (eventually_ge_atTop
    ((S.labels.firstLevel a : ℝ) + 1 + r₀/2))] with n hn
  have hh := S.harmonic a (i n) (ha n)
  exact coordinate_ricci_bound (hg (i n)) hh.atlas (Real.one_le_exp S.tolerance.1.le)
    hh.exp_comparison ((ball_subset_ball htR.le).trans (S.buffer a _ _))
    (S.source_subset a (i n) (ha n) hn)

/-- All bounds used in the common-chart limit. The limit hypothesis on
the intrinsic norms already suffices since the comparison of integrals
holds even for an infinite right hand side. -/
theorem chart_bounds (hL : Tendsto L atTop atTop)
    (hP : Tendsto (fun j => ricciSize (hg j) ((hg j).spatialBall (p j) (L j))) atTop (𝓝 0)) :
    let G := S.matrixTail a
    let R := 4 * (r₀/10)
    (∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 R)) ∧
    (∀ n, RicciCoordinates.Comparable (region 0 R) (Real.exp ε) (G n)) ∧
    (∀ n, ∀ y ∈ ball 0 R, ∀ k, RicciCoordinates.gauge (G n) k y = 0) ∧
    ∀ t, 0 < t → t < R → BoundedH₂ 0 t G ∧
      (∀ n, MemLp (RicciCoordinates.ricci (G n)) 2 (measure 0 t)) ∧
      Tendsto (fun n => eLpNorm (RicciCoordinates.ricci (G n)) 2 (measure 0 t)) atTop (𝓝 0) := by
  have hh (n : ℕ) := S.matrix_properties a (S.labels.start a + n) (Nat.le_add_right _ _)
  have hi : Tendsto (fun n => S.labels.start a + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left _ _) tendsto_id
  exact ⟨fun n => (hh n).1, fun n => (hh n).2.1, fun n => (hh n).2.2, fun t ht htR =>
    ⟨S.boundedH₂ a ht htR, fun n => S.ricci_mem a _ (Nat.le_add_right _ n) htR,
      S.ricci_tendsto a hL hP hi (fun n => Nat.le_add_right _ n) htR⟩⟩

end Curvature.Harmonic.Samples
