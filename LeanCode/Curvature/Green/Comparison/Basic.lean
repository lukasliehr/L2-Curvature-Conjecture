import Curvature.Harmonic.TensorComparison
import Curvature.Geometry.Bochner.Scalar
import Curvature.Elliptic.DifferenceQuotient.LocalBounds

/-!
# Metric comparisons on a chart subset

Part 3, `st:green:conventions` (5). The hypothesis concerns only
the specified subset of the chart. The covector components use
the differential of the inverse chart on the model basis.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped Matrix.Norms.Frobenius ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
noncomputable section

namespace Curvature.Green

open Atlas
open Harmonic (X metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {g : BilinearField I M} {χ : OpenPartialHomeomorph M X} {E : Set M} {Λ : ℝ}


structure Comparison (g : BilinearField I M) (χ : OpenPartialHomeomorph M X)
    (E : Set M) (Λ : ℝ) : Prop where
  source : E ⊆ χ.source
  one : 1 ≤ Λ
  bound : ∀ y ∈ χ '' E, ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ coefficients χ g y v v ∧
    coefficients χ g y v v ≤ Λ * ‖v‖ ^ 2

def entries (χ : OpenPartialHomeomorph M X) (q : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (y : X) : X :=
  WithLp.toLp 2 fun i => q (χ.symm y) (mfderiv I I χ.symm y (Sobolev.axis i))

def covectorLength (g : BilinearField I M) (q : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (x : M) : ℝ := √(q x ((g x).inverse (q x)))

namespace Comparison

variable (h : Comparison g χ E Λ)

include h

theorem positive : 0 < Λ := zero_lt_one.trans_le h.one

theorem target : χ '' E ⊆ χ.target := image_subset_iff.mpr fun _ hy => χ.map_source (h.source hy)

theorem mono {A : Set M} (hs : A ⊆ E) : Comparison g χ A Λ :=
  ⟨hs.trans h.source,h.one,fun _ hy => h.bound _ (image_mono hs hy)⟩

variable [IsManifold I ∞ M] (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    {y : X}

include hg hχ

private theorem pointwise (hy : y ∈ χ '' E) :
    (Λ⁻¹ ^ 3 ≤ (metricMatrix χ g y).det ∧ (metricMatrix χ g y).det ≤ Λ ^ 3) ∧
    ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (metricMatrix χ g y)⁻¹ *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ (metricMatrix χ g y)⁻¹ *ᵥ v.ofLp ≤ Λ * ‖v‖ ^ 2 := by
  have hp := (Harmonic.coordinate_metric hg hχ).pos y (h.target hy)
  have he := (positive_matrix_bounds (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian)
    (inv_pos.mpr h.positive) ((inv_le_one_of_one_le₀ h.one).trans h.one)
    (fun z => by rw [Harmonic.metric_quadratic]; exact h.bound _ hy z)).2
  rwa [inv_inv] at he

theorem density (hy : y ∈ χ '' E) :
    Λ ^ (-(3 / 2 : ℝ)) ≤ √(metricMatrix χ g y).det ∧
      √(metricMatrix χ g y).det ≤ Λ ^ (3 / 2 : ℝ) := by
  have he := (h.pointwise hg hχ hy).1
  have hp := h.positive
  have h₀ : Λ ^ (3 / 2 : ℝ) = (√Λ) ^ 3 := by
    rw [Real.rpow_div_two_eq_sqrt _ hp.le]
    norm_cast
  have hdet := ((Harmonic.coordinate_metric hg hχ).pos y (h.target hy)).det_pos
  rw [Real.rpow_neg hp.le,h₀,← inv_pow]
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [pow_right_comm,inv_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hdet.le]
    exact he.1
  · apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hdet.le,pow_right_comm,Real.sq_sqrt hp.le]
    exact he.2

omit h in
theorem covector_identity (hy : y ∈ χ.target) (q : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) :
    q (χ.symm y) ((g (χ.symm y)).inverse (q (χ.symm y))) =
      (entries χ q y).ofLp ⬝ᵥ (metricMatrix χ g y)⁻¹ *ᵥ (entries χ q y).ofLp := by
  let L : X →L[ℝ] TangentSpace I (χ.symm y) := mfderiv I I χ.symm y
  let α := (q (χ.symm y)).comp L
  have hL : Function.Surjective L := by
    unfold L
    obtain ⟨p,hp,rfl⟩ := χ.surjOn hy
    rw [χ.left_inv hp]
    exact (differential hχ hp).symm.surjective
  let w := (g (χ.symm y)).inverse (q (χ.symm y))
  obtain ⟨z,hz⟩ := hL w
  have he : coefficients χ g y z = α := by
    ext v
    change g (χ.symm y) (L z) (L v) = q (χ.symm y) (L v)
    rw [hz,show g (χ.symm y) w = _ from (hg.toSmoothMetric.invertible _).self_apply_inverse _]
  have hα : Chart.cometric (coefficients χ g) y α α = q (χ.symm y) w := by
    rw [Chart.cometric,← he,((hg.chart_metric hχ).invertible _ hy).inverse_apply_self,he]
    exact congrArg (q (χ.symm y)) hz
  rw [← hα,(hg.chart_metric hχ).cometric_sum hy (b₀).toBasis,Harmonic.gram_metricMatrix]
  have heq (i) : α ((b₀).toBasis i) = (entries χ q y).ofLp i := by
    rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    rfl
  simp only [heq,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_assoc,mul_left_comm]

theorem covector (hy : y ∈ χ '' E) (q : ∀ p : M, TangentSpace I p →L[ℝ] ℝ) :
    Λ⁻¹ * ‖entries χ q y‖ ^ 2 ≤ covectorLength g q (χ.symm y) ^ 2 ∧
      covectorLength g q (χ.symm y) ^ 2 ≤ Λ * ‖entries χ q y‖ ^ 2 := by
  have he := (h.pointwise hg hχ hy).2 (entries χ q y)
  have hn := (mul_nonneg (inv_nonneg.mpr h.positive.le) (sq_nonneg _)).trans he.1
  rw [covectorLength,covector_identity hg hχ (h.target hy),Real.sq_sqrt hn]
  exact he

omit h in
theorem of_compact (hk : IsCompact E) (hs : E ⊆ χ.source) :
    ∃ Λ : ℝ, Comparison g χ E Λ := by
  have ht : χ '' E ⊆ χ.target := image_subset_iff.mpr fun _ hy => χ.map_source (hs hy)
  have hc := hk.image_of_continuousOn (χ.continuousOn.mono hs)
  have hm := Harmonic.coordinate_metric hg hχ
  obtain ⟨a,b,ha,_,hb⟩ := Elliptic.DifferenceQuotient.compact_ellipticity hc
    (hm.regular.continuousOn.mono ht) (fun _ hy => hm.pos _ (ht hy))
  let C := max 1 (max a⁻¹ b)
  have hC : 1 ≤ C := le_max_left _ _
  have h₀ : C⁻¹ ≤ a := (inv_le_comm₀ (one_pos.trans_le hC) ha).mpr
    ((le_max_left _ b).trans (le_max_right _ _))
  have h₁ : b ≤ C := (le_max_right _ b).trans (le_max_right _ _)
  refine ⟨C,hs,hC,fun y hy v => ?_⟩
  have hv := hb y hy v
  rw [← Harmonic.metric_quadratic, matrix_form_inner,real_inner_comm]
  exact ⟨(mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)).trans hv.1,
    hv.2.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))⟩

end Comparison

end Curvature.Green
