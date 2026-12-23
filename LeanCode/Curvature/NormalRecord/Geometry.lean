import Curvature.NormalRecord.Basic

/-!
# The geometry of the normal record

For `st:fd180-1:normal-record`. The quantity `D(r) = sup_x ∫₀ʳ n|k| dt` is monotone with
`D(S) ≤ d_* ≤ 1`. It gives the comparison `e^{-2d_*}g₀ ≤ g_t ≤ e^{2d_*}g₀`. Together with
`K₀ε ≤ 1/4` and `e^{2d_*} ≤ 4/3` this implies `I/2 ≤ g_t ≤ 2I`. The leaves are maximal, so their
volumes in the labels agree, and the volume radius decreases at most by the factor `e^{-3d_*}`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.NormalRecord

open Harmonic (X volumeMeasure)
open Initial.Annulus (Parameters)
open Optical.Lapse (cartesian cartesian_metric)
open Sobolev (classicalGradient)
open Strategy.NormalGraph (metricArray metric_comparison normal_distortion_geometry
  prefixConstant prefix_initial radius_label symmetric_gradient)

universe u

/-- The volume radius does not depend on the choice of the Borel structure. -/
private theorem radius_borel {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [IsManifold 𝓘(ℝ,X) ∞ M] [T2Space M] [SecondCountableTopology M] [m : MeasurableSpace M]
    [h : BorelSpace M] {g : BilinearField 𝓘(ℝ,X) M} (hg : IsRiemannian 𝓘(ℝ,X) g) (r : ℝ) :
    (letI : MeasurableSpace M := borel M; haveI : BorelSpace M := ⟨rfl⟩; volumeRadius hg r) =
      volumeRadius hg r := by
  obtain rfl := h.measurable_eq
  rfl

namespace Record

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The quantity `D(r) = sup_x ∫₀ʳ n|k|_{g_t}(t,x) dt` in the original labels. -/
def distortion (r : ℝ) : ℝ≥0∞ :=
  ⨆ x : X, ∫⁻ t in Icc 0 r, ENNReal.ofReal (LeafHessian.slabRate N.datum.framed.product t x)

variable {t r : ℝ}

/-- The integrand of `D(r)` is `n|k|_{g_t}`. -/
theorem rate_eq (ht : t ∈ Icc 0 N.S) (x : X) :
    LeafHessian.slabRate N.datum.framed.product t x = N.datum.framed.n (t,x) *
      Green.LogLapse.K (N.datum.framed.leaf_riemannian ht) (N.datum.framed.leafK t) x :=
  N.datum.framed.slabRate_eq ht x

theorem distortion_mono : Monotone N.distortion := fun _ _ h =>
  iSup_mono fun _ => lintegral_mono_set (Icc_subset_Icc_right h)

/-- The bounds `D(0) = 0` and `0 ≤ D(r) ≤ D(S) ≤ d_* ≤ 1`, with `e^{2d_*} ≤ 4/3`. -/
theorem distortion_le (hr : r ∈ Icc 0 N.S) : N.distortion 0 = 0 ∧ 0 ≤ N.distortion r ∧
    N.distortion r ≤ N.distortion N.S ∧ N.distortion N.S ≤ ENNReal.ofReal μ.d ∧ 0 < μ.d ∧
    μ.d ≤ 1 ∧ Real.exp (2 * μ.d) ≤ 4/3 := by
  refine ⟨?_,zero_le,N.distortion_mono hr.2,N.datum.shear,μ.range.1,μ.range.2,N.tolerance⟩
  refine le_antisymm (iSup_le fun x => ?_) zero_le
  rw [Icc_self,Measure.restrict_singleton,Real.volume_singleton,zero_smul,lintegral_zero_measure]

/-- The lapse is between `1/2` and one and tends to one at infinity on every leaf. -/
theorem lapse (ht : t ∈ Icc 0 N.S) : (∀ x : X, N.datum.framed.n (t,x) ∈ Icc (1/2:ℝ) 1) ∧
    Tendsto (fun x => N.datum.framed.n (t,x)) (cocompact X) (𝓝 1) :=
  ⟨fun x => N.outputs.lapse (t,x) ⟨ht,mem_univ _⟩,N.datum.lapse_limit t ht⟩

/-- The initial metric error at every point: the operator norm of `g₀ - I` is at most `K₀ε ≤ 1/4`,
and the quadratic forms satisfy the same bound. -/
theorem initial_le (x : X) :
    ‖euclideanOperator (MetricWeights.matrix (N.datum.framed.leafMetric 0) x - 1)‖ ≤ L.K₀ * ε ∧
    L.K₀ * ε ≤ 1/4 ∧
    ∀ v : X, |N.datum.framed.g (0,x) v v - ‖v‖^2| ≤ L.K₀ * ε * ‖v‖^2 := by
  have h₀ : (0:ℝ) ∈ Icc 0 N.S := ⟨le_rfl,N.length.1.le⟩
  have hK : 0 ≤ L.K₀ * ε := mul_nonneg (zero_le_one.trans L.one_le_K₀) N.scale.1.le
  have hi : eLpNorm (LeafHessian.metricError cartesian (N.datum.framed.leafMetric 0)) ⊤ volume ≤
      ENNReal.ofReal (L.K₀ * ε) := by
    unfold LeafHessian.metricError
    rw [cartesian_metric]
    exact N.initial
  have h := LeafHessian.bound_everywhere (LeafHessian.metricError_continuous cartesian
    (N.datum.framed.leaf_riemannian h₀)) hK hi x
  refine ⟨?_,N.quarter,fun v => ?_⟩
  · unfold LeafHessian.metricError at h
    rwa [cartesian_metric] at h
  · have hq := LeafHessian.quadratic_error cartesian (N.datum.framed.leafMetric 0) x v
    rw [cartesian_metric] at hq
    exact hq.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

/-- The comparison of the leaf metrics with the initial metric. -/
theorem metric_exp (ht : t ∈ Icc 0 N.S) (x v : X) :
    Real.exp (-(2*μ.d)) * N.datum.framed.g (0,x) v v ≤ N.datum.framed.g (t,x) v v ∧
      N.datum.framed.g (t,x) v v ≤ Real.exp (2*μ.d) * N.datum.framed.g (0,x) v v :=
  metric_comparison (N.datum.R.S.coords_product N.datum.R.label) (T := N.S) rfl μ.range.1.le
    ((Strategy.Selected.distortion_framed _ _).trans_le N.datum.shear) ht x v

/-- The comparison `I/2 ≤ g_t ≤ 2I` in the original labels. -/
theorem metric_two (ht : t ∈ Icc 0 N.S) (x v : X) :
    1/2 * ‖v‖^2 ≤ N.datum.framed.g (t,x) v v ∧ N.datum.framed.g (t,x) v v ≤ 2 * ‖v‖^2 := by
  obtain ⟨h₁,h₂⟩ := N.metric_exp ht x v
  obtain ⟨-,h₃,h₄⟩ := N.initial_le x
  obtain ⟨h₅,h₆⟩ := abs_le.mp ((h₄ v).trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)))
  have hv := sq_nonneg ‖v‖
  have he : 3/4 ≤ Real.exp (-(2*μ.d)) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact N.tolerance.trans_eq (by norm_num)
  have h₇ : 3/4 * ‖v‖^2 ≤ N.datum.framed.g (0,x) v v := by linarith
  have h₈ : N.datum.framed.g (0,x) v v ≤ 5/4 * ‖v‖^2 := by linarith
  have h₉ := mul_le_mul he h₇ (by positivity) (Real.exp_pos _).le
  have h₀ := mul_le_mul N.tolerance h₈ (by linarith) (by norm_num)
  constructor <;> linarith

theorem comparable (ht : t ∈ Icc 0 N.S) :
    MetricWeights.Comparable (N.datum.framed.leafMetric t) 2 := fun x v => by
  have h := N.metric_two ht x v
  rw [one_div] at h
  exact h

/-- The volumes of the leaves agree in the original labels. -/
theorem volume_eq (ht : t ∈ Icc 0 N.S) (hr : r ∈ Icc 0 N.S) :
    volumeMeasure (N.datum.framed.leaf_riemannian ht) =
      volumeMeasure (N.datum.framed.leaf_riemannian hr) :=
  (normal_distortion_geometry N.datum.R.S.maximal
    (N.datum.R.S.coords_product N.datum.R.label)).2.2.2.1 ⟨t,ht⟩ ⟨r,hr⟩

/-- The volume radius at scale one is at least `e^{-3d_*}/2` on every leaf, for the leaves of the
slab and for the metrics in the labels. -/
theorem radius (ht : t ∈ Icc 0 N.S) :
    ENNReal.ofReal (1/2 * Real.exp (-(3*μ.d))) ≤ N.datum.R.S.maximal.v ⟨t,ht⟩ ∧
      ENNReal.ofReal (1/2 * Real.exp (-(3*μ.d))) ≤
        volumeRadius (N.datum.framed.leaf_riemannian ht) 1 := by
  have h₀ : 1/2 ≤ N.datum.R.S.maximal.v N.datum.R.S.zero := by
    have h := N.datum.R.small.data.volume
    rw [ENNReal.ofReal_div_of_pos two_pos,ENNReal.ofReal_one,ENNReal.ofReal_ofNat] at h
    exact h.trans_eq (radius_borel (N.datum.R.S.riemannian N.datum.R.S.zero) 1)
  have h := ((normal_distortion_geometry N.datum.R.S.maximal
    (N.datum.R.S.coords_product N.datum.R.label)).2.2.2.2.2 μ.d μ.range.1.le
      ((Strategy.Selected.distortion_framed _ _).trans_le N.datum.shear)).2
        N.datum.R.S.zero rfl h₀ ⟨t,ht⟩
  exact ⟨h,h.trans_eq (radius_label N.datum.R.S.maximal
    (N.datum.R.S.coords_product N.datum.R.label) ⟨t,ht⟩).symm⟩

/-- The conclusions of the graph theorem `st:a28-normal-graph:prefix` in the original labels. -/
theorem graph : type_of% (N.datum.normal_graph (N.sizes.2.2.2.2.1.trans N.unit)) :=
  N.datum.normal_graph (N.sizes.2.2.2.2.1.trans N.unit)

/-- The gradient of the initial metric is at most ε in `L²(dx)` and the gradients of the metrics are
bounded in `L³(dx)`. -/
theorem gradient_le :
    eLpNorm (classicalGradient (metricArray N.datum.framed 0)) 2 volume ≤ ENNReal.ofReal ε ∧
      ⨆ t ∈ Icc 0 N.S, eLpNorm (classicalGradient (metricArray N.datum.framed t)) 3 volume < ⊤ := by
  refine ⟨le_trans (le_of_eq ?_) N.graph.1.2.2.2,N.datum.gradient_three.2.2⟩
  let Z := Strategy.Selected.joined N.datum.D
  refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
  have hs : ContDiff ℝ ∞ (Atoms.NormalizedWeights.scaleH Z.g) :=
    Z.fields.g_smooth.comp (contDiff_const_smul (4:ℝ))
  rw [← symmetric_gradient hs,← prefix_initial N.datum.s.property.symm N.datum.R.S.positive
    N.datum.development]
  rfl

/-- The connection bounds of `st:fm039-2:graph-connection-bounds` at m, from (B3) and the first two
terms of (B4) at the final time. -/
theorem connection : N.datum.framed.ConnectionBounds N.q.m := N.datum.connection_bounds

/-- The exterior data at `2e^{2d_*}` for the optical charts. -/
def exteriorData : Strategy.Provisional.ExteriorData L.choices.toPreparation N.datum.input
    N.datum.threshold (prefixConstant μ.d) N.datum.geometry.transported :=
  N.datum.exteriorData N.outputs N.threshold

end Record

end Curvature.NormalRecord
