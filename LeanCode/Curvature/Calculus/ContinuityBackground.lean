import Curvature.Calculus.FiniteSchwarz
import Curvature.Calculus.PatchBackground
import Curvature.Calculus.MetricMatrix
import Curvature.Calculus.SqrtLiminf
import Curvature.Calculus.OpenAgreement
import Curvature.Measure.Holder
import Curvature.Measure.BallVolume
import Curvature.Registration.ChartCover

/-!
# Continuity and restart background

Remarks 137.10 and 133.9. The items below use the original filters
and extended sizes, so zero measure, empty sets, and infinite sizes
do not need special positivity assumptions.

* (1),(2) For chart covers use `Registration.countable_chart_cover`.
  `IsRiemannian.componentMetric`, `IsRiemannian.compact_length_ball`,
  `SmoothMetric.volumeMeasure_properties` and the path API implement
  the distance and volume conventions.
* (4),(5),(6),(8),(9),(12) Use the compactness statements below,
  `open_agreement`, `array_cauchy`, `Piecewise.piecewise_integral`,
  `Coarea.interval_right`, `HasFDerivAt.comp`, `mfderiv_comp` and
  `smooth_chart_composition`.
* (14),(16),(19),(20) For the form calculations use `diagonal_form`,
  `MatrixBounds.elliptic`, `MetricMatrix.spectral`, `MetricMatrix.relative`,
  `MetricMatrix.norm_sq`, `MetricMatrix.continuousOn_squared` and
  `MetricMatrix.continuousOn_density`. For square roots of lower limits
  use `sqrt_liminf_ennreal` and `sqrt_liminf_real`.
* (24),(26),(29) The chart inverse is `chart_inverse`. For real intervals
  use `Coarea.mean_value`, `Coarea.strictMonoOn_pieces`,
  `Coarea.interval_inter`, `Coarea.interval_connected`, and
  `Coarea.interval_values`.
* (31),(32) Arithmetic and measure identities are below.
  The two supremum rules are `iSup_le` and `iSup_mono`.

See `st:main-apriori-input:background`, `st:mixed-coordinates:fixed-restart:background`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff
noncomputable section

namespace Curvature.ContinuityBackground

theorem compact_image {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {K : Set X} {f : X → Y} (hk : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact (f '' K) ∧ UniformContinuousOn f K ∧ TotallyBounded K :=
  ⟨hk.image_of_continuousOn hf,hk.uniformContinuousOn_of_continuous hf,hk.totallyBounded⟩

theorem finite_net {X : Type*} [PseudoMetricSpace X] {K : Set X}
    (hk : TotallyBounded K) {ε : ℝ} (he : 0 < ε) :
    ∃ F ⊆ K, F.Finite ∧ K ⊆ ⋃ x ∈ F, Metric.ball x ε :=
  Metric.finite_approx_of_totallyBounded hk ε he

theorem sequential {X : Type*} [MetricSpace X] (K : Set X) :
    (IsClosed K ↔ IsSeqClosed K) ∧ (IsCompact K ↔ IsSeqCompact K) :=
  ⟨isSeqClosed_iff_isClosed.symm,⟨IsCompact.isSeqCompact,IsSeqCompact.isCompact⟩⟩

theorem closed_bounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {K : Set X} (hc : IsClosed K) (hb : Bornology.IsBounded K) : IsCompact K :=
  Metric.isCompact_of_isClosed_isBounded hc hb

theorem compact_operations {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K L : Set X} {S : Set Y} (hk : IsCompact K) (hl : IsCompact L) (hs : IsCompact S) :
    IsCompact (K ∪ L) ∧ IsCompact (K ×ˢ S) := ⟨hk.union hl,hk.prod hs⟩

theorem connected_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hk : IsPathConnected K) {f : X → Y} (hf : ContinuousOn f K) :
    IsConnected (f '' K) := hk.isConnected.image _ hf

theorem disjoint_cover {X : Type*} [TopologicalSpace X] {U V K : Set X}
    (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V) (hc : K ⊆ U ∪ V)
    (hk : IsPreconnected K) : K ⊆ U ∨ K ⊆ V :=
  IsPreconnected.subset_or_subset hu hv hd hc hk

theorem maximum {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) (hn : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ x ∈ K, IsMaxOn f K x := hk.exists_isMaxOn hn hf

theorem infimum {K : Set ℝ} (hk : IsCompact K) (hn : K.Nonempty) :
    sInf K ∈ K := hk.sInf_mem hn

theorem upper_endpoint {S : Set ℝ} (hn : S.Nonempty) (hb : BddAbove S) :
    IsLUB S (sSup S) ∧ ∀ t < sSup S, ∃ r ∈ S, t < r :=
  ⟨isLUB_csSup hn hb,fun _ => exists_lt_of_lt_csSup hn⟩

theorem unbounded {S : Set ℝ} (hb : ¬BddAbove S) (t : ℝ) : ∃ r ∈ S, t < r := by
  by_contra! h
  exact hb ⟨t,h⟩

theorem unique_limit {X Y : Type*} [TopologicalSpace Y] [T2Space Y] {l : Filter X} [l.NeBot]
    {f : X → Y} {a b : Y} (ha : Tendsto f l (𝓝 a)) (hb : Tendsto f l (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

theorem lower_limit {X D : Type*} [MeasurableSpace X] (μ : Measure X)
    (l : Filter D) [l.IsCountablyGenerated] {f : D → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, liminf (fun i => f i x) l ∂μ) ≤ liminf (fun i => ∫⁻ x, f i x ∂μ) l :=
  lintegral_liminf_le hf

theorem finite_integral {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] (f : X → ℝ≥0∞) :
    Measurable f ∧ (∫⁻ x, f x ∂Measure.count) = ∑ x, f x :=
  ⟨measurable_of_countable f,by rw [lintegral_count,tsum_fintype]⟩

theorem tail_change {f g : ℕ → ℝ≥0∞} (he : ∀ i ≥ 1, f i = g i) :
    liminf f atTop = liminf g atTop :=
  liminf_congr ((eventually_ge_atTop 1).mono he)

theorem lower_limit_eq {X : Type*} {l : Filter X} [l.NeBot] {f : X → ℝ≥0∞} {a : ℝ≥0∞}
    (h : Tendsto f l (𝓝 a)) : liminf f l = a := h.liminf_eq

theorem conversion {x y : ℝ≥0∞} (hx : x < ⊤) (hy : y < ⊤) :
    ENNReal.ofReal x.toReal = x ∧ (x.toReal ≤ y.toReal ↔ x ≤ y) :=
  ⟨ENNReal.ofReal_toReal hx.ne,ENNReal.toReal_le_toReal hx.ne hy.ne⟩

theorem arithmetic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let e := ENNReal.ofReal
    (e a).toReal = a ∧ (a ≤ b → e a ≤ e b) ∧ e (a+b) = e a + e b ∧
    (∀ c, e (a*c) = e a * e c) ∧ (∀ c, 0 < c → e (b/c) = e b / e c) ∧
    e a ^ (1/2:ℝ) = e (Real.sqrt a) :=
  ⟨ENNReal.toReal_ofReal ha,ENNReal.ofReal_le_ofReal,ENNReal.ofReal_add ha hb,
    fun _ => ENNReal.ofReal_mul ha,fun _ => ENNReal.ofReal_div_of_pos,
    by rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]⟩

theorem powers (x : ℝ≥0∞) (u : ℝ) (n : ℕ) :
    x ^ (u*n) = (x ^ u)^n ∧ x ^ (1/2:ℝ) = (x ^ (1/4:ℝ))^2 :=
  ⟨ENNReal.rpow_mul_natCast _ _ _,by rw [← ENNReal.rpow_mul_natCast]; norm_num⟩

theorem restricted {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {f : X → ℝ≥0∞} (hf : Measurable f) (g : X → ℝ≥0∞) (a : ℝ≥0∞) :
    Measurable (A.indicator f) ∧ (∫⁻ x, A.indicator f x ∂μ) = ∫⁻ x in A, f x ∂μ ∧
    μ.restrict A B = μ (B ∩ A) ∧ (∫⁻ x, f x + g x ∂μ) =
      (∫⁻ x, f x ∂μ) + (∫⁻ x, g x ∂μ) ∧ (∫⁻ _ : X, a ∂μ) = a * μ univ :=
  ⟨hf.indicator ha,lintegral_indicator ha f,Measure.restrict_apply hb,
    lintegral_add_left hf g,lintegral_const a⟩

theorem increasing_domains {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {D : ℕ → Set X} (h : Monotone D) (f : X → ℝ≥0∞) :
    Monotone (fun n => ∫⁻ x in D n, f x ∂μ) ∧
      Tendsto (fun n => ∫⁻ x in D n, f x ∂μ) atTop (𝓝 (∫⁻ x in ⋃ n, D n, f x ∂μ)) := by
  have hm : Monotone (fun n => ∫⁻ x in D n, f x ∂μ) := fun _ _ h' => lintegral_mono_set (h h')
  rw [setLIntegral_iUnion_of_directed f h.directed_le]
  exact ⟨hm,tendsto_atTop_iSup hm⟩

theorem young (s t : ℝ) : 2*s*t ≤ s^2+t^2 := by nlinarith [sq_nonneg (s-t)]

theorem compact_volume {K : Set (EuclideanSpace ℝ (Fin 3))} (hk : IsCompact K) :
    ∃ r > 0, K ⊆ Metric.ball 0 r ∧ volume K ≤ ENNReal.ofReal r ^ 3 *
      ENNReal.ofReal (Real.pi*4/3) ∧ volume K < ⊤ := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hk.isBounded
  let R := |r|+1
  have hsub := hr.trans (Metric.closedBall_subset_ball (show r < R from
    (le_abs_self r).trans_lt (lt_add_one _)))
  exact ⟨R,by unfold R; positivity,hsub,
    (measure_mono hsub).trans_eq (EuclideanSpace.volume_ball_fin_three _ _),hk.measure_lt_top⟩

end Curvature.ContinuityBackground
