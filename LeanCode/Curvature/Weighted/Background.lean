import Curvature.Weighted.Background.Volume
import Curvature.Weighted.Sums
import Curvature.Parabolic.Background
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Weighted Sobolev background

Remark 5.1, `st:weighted:background`. The dilation, representative and
L² identities are in `Background.Volume`. For B2 the dominated convergence
and complete Lᵖ statements are `Parabolic.dominated_convergence` and
`Parabolic.lp_complete`. For B6 the Banach chain rule and composition
are `Parabolic.chain_rule` and `Parabolic.smooth_composition`.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal Topology BoundedContinuousFunction ContDiff

namespace Curvature.Weighted

section Convergence

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

theorem conjugate_holder {a b : Y → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    {p q : ℝ} (h : p.HolderConjugate q) :
    (∫⁻ y, a y * b y ∂μ) ≤ size μ p a * size μ q b :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ h ha hb

theorem norm_convergence_in_measure {E ι : Type*} [NormedAddCommGroup E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ι → Lp E p μ} {f : Lp E p μ} {l : Filter ι}
    (hu : Tendsto u l (𝓝 f)) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => μ {x | ε ≤ edist (u n x) (f x)}) l (𝓝 0) :=
  tendstoInMeasure_of_tendsto_Lp hu

theorem subsequence_ae {E : Type*} [PseudoEMetricSpace E]
    {u : ℕ → Y → E} {f : Y → E} (hu : TendstoInMeasure μ u atTop f) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, Tendsto (fun i => u (σ i) x) atTop (𝓝 (f x)) :=
  hu.exists_seq_tendsto_ae

end Convergence

section Calculus

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ∞ω}

theorem bilinear_chain (B : E →L[ℝ] F →L[ℝ] G) {f : D → E} {g : D → F}
    {f' : D →L[ℝ] E} {g' : D →L[ℝ] F} {x : D} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (v : D) :
    fderiv ℝ (fun y => B (f y) (g y)) x v = B (f' v) (g x) + B (f x) (g' v) := by
  rw [(B.hasFDerivAt_of_bilinear hf hg).fderiv]
  exact add_comm _ _

theorem smooth_add {S : Set D} {f g : D → E}
    (hf : ContDiffOn ℝ m f S) (hg : ContDiffOn ℝ m g S) :
    ContDiffOn ℝ m (fun x => f x + g x) S := hf.add hg

theorem smooth_mul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {S : Set D} {f g : D → A} (hf : ContDiffOn ℝ m f S) (hg : ContDiffOn ℝ m g S) :
    ContDiffOn ℝ m (fun x => f x * g x) S := hf.mul hg

theorem smooth_inverse_power {S : Set D} {f : D → ℝ}
    (hf : ContDiffOn ℝ m f S) (hn : ∀ x ∈ S, f x ≠ 0) (p : ℝ) :
    ContDiffOn ℝ m (fun x => (f x)⁻¹) S ∧ ContDiffOn ℝ m (fun x => f x ^ p) S :=
  ⟨hf.inv hn, hf.rpow_const_of_ne hn⟩

theorem integral_derivative [CompleteSpace E] {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (v x) x) (hv : IntervalIntegrable v volume a b) :
    (∫ x in a..b, v x) = u b - u a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab]) hv

theorem interval_parts {a b : ℝ} (hab : a ≤ b) {u v du dv : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (du x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hi : IntervalIntegrable du volume a b) (hj : IntervalIntegrable dv volume a b) :
    (∫ x in a..b, u x * dv x) = u b * v b - u a * v a - ∫ x in a..b, du x * v x :=
  intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]) hi hj

theorem interval_integrable_deriv {a b : ℝ} {S : Set ℝ} {u : ℝ → E} (ho : IsOpen S)
    (hS : uIcc a b ⊆ S) (hu : ContDiffOn ℝ 1 u S) :
    IntervalIntegrable (deriv u) volume a b :=
  ((hu.continuousOn_deriv_of_isOpen ho le_rfl).mono hS).intervalIntegrable

end Calculus

section Compactness

variable {Y Z : Type*}

theorem compact_image [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z} {K : Set Y}
    (hK : IsCompact K) (hf : Continuous f) : IsCompact (f '' K) := hK.image hf

theorem compact_balls [PseudoMetricSpace Y] {K : Set Y} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ t ⊆ K, t.Finite ∧ K ⊆ ⋃ x ∈ t, Metric.ball x r := hK.finite_cover_balls hr

theorem continuous_uniform [UniformSpace Y] [UniformSpace Z] {K : Set Y} (hK : IsCompact K)
    {f : Y → Z} (hf : ContinuousOn f K) : UniformContinuousOn f K :=
  hK.uniformContinuousOn_of_continuous hf

theorem uniform_limit [TopologicalSpace Y] [UniformSpace Z] {ι : Type*} {l : Filter ι}
    {u : ι → Y → Z} {f : Y → Z} (hu : TendstoUniformly u f l)
    (hc : ∃ᶠ n in l, Continuous (u n)) : Continuous f := hu.continuous hc

theorem compact_subsequence [TopologicalSpace Y] [FirstCountableTopology Y]
    {K : Set Y} (hK : IsCompact K) {u : ℕ → Y} (hu : ∀ n, u n ∈ K) :
    ∃ x ∈ K, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x) :=
  hK.tendsto_subseq hu

theorem compact_closure [TopologicalSpace Y] [CompactSpace Y] [PseudoMetricSpace Z]
    [T2Space Z] {K : Set Z} (hK : IsCompact K) (A : Set (Y →ᵇ Z))
    (hA : ∀ f : Y →ᵇ Z, ∀ x, f ∈ A → f x ∈ K)
    (he : Equicontinuous (fun f : A => ⇑f.val)) : IsCompact (closure A) :=
  BoundedContinuousFunction.arzela_ascoli K hK A hA he

theorem positive_open [TopologicalSpace Y] [MeasurableSpace Y] (μ : Measure Y)
    [μ.IsOpenPosMeasure] {U : Set Y} (ho : IsOpen U) (hne : U.Nonempty) : 0 < μ U :=
  ho.measure_pos μ hne

theorem finite_compact [TopologicalSpace Y] [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasureOnCompacts μ] {K : Set Y} (hK : IsCompact K) : μ K < ⊤ :=
  hK.measure_lt_top

theorem euclidean_volume_haar : (volume : Measure X).IsAddHaarMeasure := inferInstance

end Compactness
end Curvature.Weighted
