import Curvature.Geometry.OpenVolume
import Curvature.LeafHessian.Geometry
import Curvature.Strategy.Framed.Estimates.LeafFrame
import Curvature.Strategy.Framed.Estimates.Low

/-!
# One chart on every leaf

Step 2 of `st:a20-reference-lapse:critical`. The global comparison of the metrics gives the errors
of the inverse and of the flux matrix in the original coordinates. The inverse error also bounds
`g - I`, and the vacuum budget bounds the Ricci tensor and the rotations of the spatial frame.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse

open Framed (len)
open Green.LogLapse (R)
open Harmonic (X volumeMeasure)
open LeafHessian (HessianData initialTolerance inverseError metricError slabRate timeTolerance)
open LeafInverse (fluxError)
open MetricWeights (Comparable matrix)
open ReferenceLapse (chartTolerance)

local notation "S" => 𝓘(ℝ,X)

/-- When `A` has norm at most a, the error of `A` is at most a times the error of `A⁻¹`. -/
theorem error_of_inverse {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) {a b : ℝ}
    (h₁ : ‖euclideanOperator A‖ ≤ a) (h₂ : ‖euclideanOperator (A⁻¹ - 1)‖ ≤ b) :
    ‖euclideanOperator (A - 1)‖ ≤ a * b := by
  have h : euclideanOperator (A - 1) =
      -(euclideanOperator A ∘L euclideanOperator (A⁻¹ - 1)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [neg_apply,ContinuousLinearMap.comp_apply,← euclideanOperator_mul,Matrix.mul_sub,
      Matrix.mul_nonsing_inv _ hA,Matrix.mul_one,euclideanOperator_apply,euclideanOperator_apply,
      ← neg_sub 1 A,Matrix.neg_mulVec]
    rfl
  rw [h,norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

/-- An essential bound of a continuous function holds everywhere when open sets have positive
measure. -/
theorem sup_everywhere {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure Y}
    [μ.IsOpenPosMeasure] {f : Y → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (h : eLpNorm f ⊤ μ ≤ ENNReal.ofReal c) (y : Y) : |f y| ≤ c := by
  have h₁ : ∀ᵐ y ∂μ, |f y| ≤ c := by
    filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := f)] with y hy
    rw [← eLpNorm_exponent_top,← ofReal_norm] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp (hy.trans h)
  have h₂ := Measure.dense_of_ae h₁ y
  rwa [(isClosed_le hf.abs continuous_const).closure_eq] at h₂

namespace Framed

variable {s : ℝ} (B : Framed s) {t : ℝ}

/-- The quantity `sup_x ∫₀ˢ n|k| dt` of a normal product. -/
def distortion : ℝ≥0∞ := ⨆ x : X, ∫⁻ r in Icc 0 s, ENNReal.ofReal (slabRate B.product r x)

/-- The scalar `n|k|` on a leaf. -/
theorem slabRate_eq (ht : t ∈ Icc 0 s) (x : X) : slabRate B.product t x =
    B.n (t,x) * Green.LogLapse.K (B.leaf_riemannian ht) (B.leafK t) x := dif_pos ht

/-- The size `‖g(0) - I‖` of the initial metric error in the essential operator norm. -/
def initialError : ℝ≥0∞ :=
  eLpNorm (fun x => euclideanOperator (matrix (B.leafMetric 0) x - 1)) ⊤ volume

/-- The comparison of all leaves with the Euclidean metric in the original coordinates. -/
theorem leaf_comparison {K γ η : ℝ} (hK : 1 ≤ K) (hγ : γ ∈ Ioo (0:ℝ) (1/10))
    (hη : η ≤ initialTolerance K γ) (hi : B.initialError ≤ ENNReal.ofReal (K*η))
    (hD : B.distortion ≤ ENNReal.ofReal (timeTolerance γ)) (ht : t ∈ Icc 0 s) :
    Comparable (B.leafMetric t) 2 ∧
      eLpNorm (inverseError cartesian (B.leafMetric t)) ⊤ volume +
        eLpNorm (fluxError cartesian (B.leafMetric t)) ⊤ volume ≤ ENNReal.ofReal γ := by
  have hi' : eLpNorm (metricError cartesian (B.product.h 0)) ⊤ volume ≤ ENNReal.ofReal (K*η) := by
    unfold metricError
    rw [cartesian_metric]
    exact hi
  have hD' : ⨆ x : X, ∫⁻ r in Icc 0 t, ENNReal.ofReal (slabRate B.product r x) ≤
      ENNReal.ofReal (timeTolerance γ) := le_trans (iSup_mono fun x =>
    lintegral_mono_set (Icc_subset_Icc_right ht.2)) hD
  have h := LeafHessian.slab_comparison B.product cartesian rfl hK hγ ht hη hi' hD'
  rw [cartesian_metric,add_comm] at h
  exact h

/-- A small inverse error gives the numerical chart tolerance for the metric itself. -/
theorem near_of_inverse {γ : ℝ} (ht : t ∈ Icc 0 s) (hc : Comparable (B.leafMetric t) 2)
    (hγ : 2*γ ≤ chartTolerance) (hγ₀ : 0 ≤ γ)
    (h : eLpNorm (inverseError cartesian (B.leafMetric t)) ⊤ volume ≤ ENNReal.ofReal γ) :
    B.Near t := by
  have hp (x : X) := LeafInverse.matrix_pos cartesian (B.leaf_riemannian ht) x
  unfold inverseError at h
  rw [cartesian_metric] at hp h
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hγ)
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_le_eLpNormEssSup (μ := (volume : Measure X))
    (f := fun y => euclideanOperator ((matrix (B.leafMetric t) y)⁻¹ - 1))] with x hx
  rw [← eLpNorm_exponent_top,← ofReal_norm] at hx
  exact error_of_inverse (isUnit_iff_ne_zero.mpr (hp x).det_pos.ne')
    (MetricWeights.matrix_bounds (B.leaf_riemannian ht) one_le_two hc x).2.2.1
      ((ENNReal.ofReal_le_ofReal_iff hγ₀).mp (hx.trans h))

end Framed

/-- The chart data of a leaf in the given spatial frame and the original coordinates. -/
theorem NormalData.hessian_data {s m : ℝ} (D : NormalData s m) {R₀ L γ β : ℝ} (hR : 1 ≤ R₀)
    (hL : 1 ≤ L) (hγ : γ ∈ Ioo (0:ℝ) (1/10)) (hβ : β ∈ Ioo (0:ℝ) (1/10)) (hm : m ≤ 1) {t : ℝ}
    (ht : t ∈ Icc 0 s) (hc : Comparable (D.leafMetric t) 2)
    (he : eLpNorm (inverseError cartesian (D.leafMetric t)) ⊤ volume +
      eLpNorm (fluxError cartesian (D.leafMetric t)) ⊤ volume ≤ ENNReal.ofReal γ)
    (h : D.Budget ht (ENNReal.ofReal (L*m))) :
    HessianData cartesian (D.leafBasis ht) (D.leaf_riemannian ht) R₀ (4*L) γ β := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have ha : 0 ≤ L*m := mul_nonneg hL₀ D.size.le
  have hq₀ : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hq : √2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have key {p : ℝ≥0∞} (hp : D.leafNorm t p D.pairs ≤ ENNReal.ofReal (L*m)) :
      eLpNorm ((D.leafBasis ht).rotationSize (D.leaf_riemannian ht)) p
        (volumeMeasure (D.leaf_riemannian ht)) ≤ ENNReal.ofReal (√2 * (L*m)) :=
    ((D.leafNorm_bound ht D.pairs_smooth ha hp).scale hq₀).bound fun x => by
      rw [D.leafBasis_rotationSize ht x,abs_of_nonneg (Framed.len_nonneg _ _)]
      exact D.rotationArray_len ⟨ht,mem_univ _⟩
  refine ⟨⟨hR,by linarith,hγ,hβ⟩,(cartesian_metric (D.leafMetric t)).symm ▸ hc,he,?_⟩
  refine (add_le_ofReal (by positivity) (by positivity) (add_le_ofReal ha (by positivity) h.ricci
    (key h.pairs_three)) (key h.pairs_six)).trans (ENNReal.ofReal_le_ofReal ?_)
  have h₁ : L*m ≤ L := mul_le_of_le_one_right hL₀ hm
  have h₂ : √2 * (L*m) ≤ 3/2 * (L*m) := mul_le_mul_of_nonneg_right hq ha
  linarith

end Curvature.Optical.Lapse
