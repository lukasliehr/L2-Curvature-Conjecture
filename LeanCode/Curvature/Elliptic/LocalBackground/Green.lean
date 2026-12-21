import Curvature.Elliptic.LocalBackground.Line
import Curvature.Elliptic.LocalBackground.Harnack
import Curvature.Elliptic.LocalBackground.Cutoff
import Curvature.Elliptic.Background.Integration
import Curvature.Elliptic.CZBackground.Euclidean
import Curvature.Geometry.HarmonicBackground.Topology
import Curvature.Measure.SpectralBounds
import Curvature.Optical.Background
import Mathlib.Analysis.MeanInequalities

/-!
# Local tools for the Green function argument

`st:green:background`. The items sharing earlier declarations are as follows.

* (1) `partition`, `sigma_compact` and `compact_cutoff`.
* (3) `lipschitz_representative` on a closed interval and
  `lipschitz_on_compact_interval` for smooth data.
* (5) `HarmonicBackground.finite_cover` and `Optical.disjoint_open_cover`.
* The inequalities use `holder_one`; the Lᵖ completeness result is
  `Elliptic.lp_complete`.
* The integral statements use `fatou_extended` for both measurable
  and a.e. measurable data, `Wave.dominated_integral_seq` and
  `dilation_image`, `dilation_image_completion`. Ball finiteness follows
  from `CZ.ball_finite` and `CZ.proper_euclidean`.
* Compactness uses `HarmonicBackground.closed_compact`,
  `Optical.compact_extrema` and `Optical.compact_iff_closed_bounded`.
* The spectral statement uses `spectral_bounds` and `inverse_eigenvalues`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix

namespace Curvature.Elliptic.LocalBackground

theorem lipschitz_interval {h : ℝ → ℝ} {a b L : ℝ}
    (hL : 0 ≤ L) (hh : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |h s - h t| ≤ L * |s-t|) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, |g t| ≤ L) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt h (g t) t) ∧
      ∀ s t, a ≤ s → s ≤ t → t ≤ b → IntervalIntegrable g volume s t ∧
        h t - h s = ∫ x in s..t, g x := by
  obtain ⟨g,hm,hb,hd,hi⟩ := lipschitz_representative (I := Icc a b) (f := h) hL
    (fun s hs t ht => by rw [Real.norm_eq_abs]; exact hh s hs t ht)
  rw [interior_Icc] at hd
  exact ⟨g,hm,fun t => by simpa using hb t,hd,
    fun s t ha hs hb => (hi s t hs (Icc_subset_Icc ha hb)).2⟩

theorem preconnected_overlap {X : Type*} [TopologicalSpace X] {A U V : Set X}
    (h : IsPreconnected A) (hu : IsOpen U) (hv : IsOpen V) (hs : A ⊆ U ∪ V)
    (hu' : (A ∩ U).Nonempty) (hv' : (A ∩ V).Nonempty) :
    (A ∩ (U ∩ V)).Nonempty := h U V hu hv hs hu' hv'

theorem lp_structure {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp E p μ) :
    Nonempty (NormedAddCommGroup (Lp E p μ)) ∧ ‖u‖ = (eLpNorm u p μ).toReal :=
  ⟨⟨inferInstance⟩,Lp.norm_def u⟩

theorem weighted_geometric {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s + t = 1) :
    a ^ s * b ^ t ≤ s * a + t * b :=
  Real.geom_mean_le_arith_mean2_weighted hs ht ha hb h

theorem quadratic_young (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    2 * a * b ≤ δ * a^2 + δ⁻¹ * b^2 := by
  rw [← mul_le_mul_iff_right₀ hδ]
  rw [mul_add, ← mul_assoc δ δ⁻¹, mul_inv_cancel₀ hδ.ne']
  nlinarith [sq_nonneg (δ*a-b)]

theorem positive_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] (x : X) {r : ℝ} (hr : 0 < r) :
    0 < μ (ball x r) := Metric.measure_ball_pos μ x hr

theorem euclidean_balls (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    b.toBasis.addHaar = volume ∧ MeasurableSet (ball x r) ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 3))).completion (ball x r : Set (EuclideanSpace ℝ (Fin 3))) =
        volume (ball x r) ∧
      volume (ball x r) < ⊤ ∧ (0 < r → 0 < volume (ball x r)) :=
  ⟨OrthonormalBasis.addHaar_eq_volume _, measurableSet_ball,Measure.completion_apply _ _,
    CZ.ball_finite _ _ _, positive_ball _ _⟩

theorem compact_product {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {L : Set Y} (hK : IsCompact K) (hL : IsCompact L) :
    IsCompact (K ×ˢ L) := hK.prod hL

theorem compact_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K) :
    IsCompact (f '' K) := hK.image_of_continuousOn hf

theorem compact_closed {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) : IsClosed K := hK.isClosed

/-- All conclusions use the same orthonormal basis, including the
inverse matrix equation when all eigenvalues are nonzero. -/
theorem symmetric_spectrum {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ} (h : H.IsSymm) :
    ∃ (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (l : Fin d → ℝ),
      (∀ i, H *ᵥ (e i).ofLp = l i • (e i).ofLp) ∧ H.det = ∏ i, l i ∧
      (∀ a b : ℝ, (∀ v : EuclideanSpace ℝ (Fin d),
        a * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ H *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ H *ᵥ v.ofLp ≤ b * ‖v‖ ^ 2) ↔
        ∀ i, a ≤ l i ∧ l i ≤ b) ∧
      ((∀ i, l i ≠ 0) → ∀ i, H⁻¹ *ᵥ (e i).ofLp = (l i)⁻¹ • (e i).ofLp) := by
  have hh := Matrix.isHermitian_iff_isSymm.mpr h
  exact ⟨hh.eigenvectorBasis,hh.eigenvalues,hh.mulVec_eigenvectorBasis,
    by simpa using hh.det_eq_prod_eigenvalues,spectral_bounds hh,
    fun hn => (inverse_eigenvalues hh hn).2⟩

end Curvature.Elliptic.LocalBackground
