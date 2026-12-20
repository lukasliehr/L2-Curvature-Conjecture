import Curvature.Harmonic.LimitBackground
import Curvature.Harmonic.TensorNorm
import Curvature.Harmonic.Volume
import Curvature.Geometry.NormScaling

/-!
# Elliptic comparison of covariant tensor lengths and volume

Part 3, Lemma 17.37 (`st:fm019-3:tensor-comparison`). The Euclidean
length of the chart array is invariant under rotation of the model
basis. The coordinate eigenbasis therefore works simultaneously for the
two lengths. Each covariant slot contributes one inverse eigenvalue to
the square of the intrinsic length, including the empty product at rank zero.
-/

open Filter MeasureTheory Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix Real RealInnerProductSpace
noncomputable section

namespace Curvature.Harmonic

open Atlas Chart

variable {d : ℕ} {Λ : ℝ}

section Algebra

open Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {b : Basis (Fin 3) ℝ V} {L : V ≃ₗ[ℝ] Dual ℝ V} {l : Fin 3 → ℝ}

/-- In a diagonal basis, only terms with matching tuples survive. -/
private theorem diagonal_pair (hs : ∀ u v, L u v = L v u)
    (hb : (Matrix.of fun i j => L (b i) (b j)) = Matrix.diagonal l)
    (hl : ∀ i, 0 < l i) (U : Tensor V 0 d) :
    metricPair L 0 d U U =
      ∑ i, components b 0 d U i ^ 2 * ∏ k, (l (i.2 k))⁻¹ := by
  have hi : (Matrix.diagonal l)⁻¹ = Matrix.diagonal (fun i => (l i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    simp [fun i => (hl i).ne']
  have he (i j : Index (Fin 3) 0 d) : (∀ k, i.2 k = j.2 k) ↔ i = j :=
    ⟨fun h => Prod.ext (Subsingleton.elim _ _) (funext h), fun h _ => by rw [h]⟩
  rw [metricPair_components b L hs]
  simp only [hb, hi, Matrix.diagonal_apply, Fintype.prod_ite_zero, he, Finset.univ_eq_empty,
    Finset.prod_empty, one_mul, mul_ite, mul_zero, Fintype.sum_ite_eq, sq]

private theorem inverse_weight (hΛ : 0 < Λ) (hl : ∀ i, Λ⁻¹ ≤ l i ∧ l i ≤ Λ)
    (i : Fin d → Fin 3) :
    Λ⁻¹ ^ d ≤ ∏ k, (l (i k))⁻¹ ∧ (∏ k, (l (i k))⁻¹) ≤ Λ ^ d := by
  have hp (k) := (inv_pos.mpr hΛ).trans_le (hl (i k)).1
  constructor
  · have h := Finset.prod_le_prod (s := Finset.univ) (fun _ _ => (inv_pos.mpr hΛ).le)
      (fun k _ => (inv_le_inv₀ hΛ (hp k)).mpr (hl (i k)).2)
    simpa using h
  · have h := Finset.prod_le_prod (s := Finset.univ) (fun k _ => (inv_pos.mpr (hp k)).le)
      (fun k _ => (inv_le_comm₀ (hp k) hΛ).mpr (hl (i k)).1)
    simpa using h

private theorem diagonal_comparison (hs : ∀ u v, L u v = L v u)
    (hb : (Matrix.of fun i j => L (b i) (b j)) = Matrix.diagonal l)
    (hΛ : 0 < Λ) (hl : ∀ i, Λ⁻¹ ≤ l i ∧ l i ≤ Λ) (U : Tensor V 0 d) :
    let A : EuclideanSpace ℝ (Index (Fin 3) 0 d) := WithLp.toLp 2 (components b 0 d U)
    Λ⁻¹ ^ d * ‖A‖ ^ 2 ≤ metricPair L 0 d U U ∧
    metricPair L 0 d U U ≤ Λ ^ d * ‖A‖ ^ 2 := by
  intro A
  rw [diagonal_pair hs hb (fun i => (inv_pos.mpr hΛ).trans_le (hl i).1),
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (inverse_weight hΛ hl i.2).1 (sq_nonneg _)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm (Λ ^ d)]
    exact mul_le_mul_of_nonneg_left (inverse_weight hΛ hl i.2).2 (sq_nonneg _)

end Algebra

local notation "I" => 𝓘(ℝ, X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {p : M} {χ : OpenPartialHomeomorph M X}

/-- Pull the model inner product back by the actual chart differential.
Both coordinate arrays compute the norm for this single bilinear form. -/
theorem coordinate_array_isometry (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source)
    (b c : OrthonormalBasis (Fin 3) ℝ X) (U : Tensor (TangentSpace I p) 0 d) :
    ‖WithLp.toLp 2 (Tensor.components (coordinateBasis hχ hp b.toBasis) 0 d U)‖ =
      ‖WithLp.toLp 2 (Tensor.components (coordinateBasis hχ hp c.toBasis) 0 d U)‖ := by
  letI := tangent_finite I p
  let D := (differential hχ hp).toLinearEquiv
  let B : LinearMap.BilinForm ℝ (TangentSpace I p) :=
    LinearMap.BilinForm.comp (innerₗ X) D.toLinearMap D.toLinearMap
  have hB (v) (hv : v ≠ 0) : 0 < B v v :=
    real_inner_self_pos.mpr ((map_ne_zero_iff D D.injective).mpr hv)
  let L := B.toDual (Tensor.positive_nondegenerate hB)
  have he (e : OrthonormalBasis (Fin 3) ℝ X) (i j : Fin 3) :
      L (coordinateBasis hχ hp e.toBasis i) (coordinateBasis hχ hp e.toBasis j) =
        if i = j then 1 else 0 := by
    change ⟪D (D.symm (e i)), D (D.symm (e j))⟫ = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, e.inner_eq_ite]
  exact (Tensor.metricNorm_ortho (he b) U).symm.trans (Tensor.metricNorm_ortho (he c) U)

omit [IsManifold I ∞ M] in
private theorem metric_bilinear (χ : OpenPartialHomeomorph M X) (g : BilinearField I M)
    (y v w : X) : v.ofLp ⬝ᵥ metricMatrix χ g y *ᵥ w.ofLp = coefficients χ g y v w := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have he (u : X) : b.equivFun.symm u.ofLp = u := by
    apply b.equivFun.symm_apply_eq.mpr
    ext i
    simp [b]
  rw [← gram_metricMatrix, gram, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  change coefficients χ g y (b.equivFun.symm v.ofLp) (b.equivFun.symm w.ofLp) = _
  rw [he, he]

private theorem coordinate_diagonal (hg : IsRiemannian I g)
    (hχ : χ ∈ maximalAtlas I ∞ M) (hp : p ∈ χ.source) (hc : Comparison g χ Λ) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ X) (l : Fin 3 → ℝ),
      gram (coefficients χ g (χ p)) e.toBasis = Matrix.diagonal l ∧
      ∀ i, Λ⁻¹ ≤ l i ∧ l i ≤ Λ := by
  have hy := χ.map_source hp
  have hs := ((coordinate_metric hg hχ).pos _ hy).isHermitian
  obtain ⟨e, l, he, _, _, hb⟩ :=
    LimitBackground.symmetric_spectrum (Matrix.isHermitian_iff_isSymm.mp hs)
  refine ⟨e, l, ?_, hb _ _ fun v => ?_⟩
  · ext i j
    rw [gram_apply, Matrix.diagonal_apply]
    change coefficients χ g (χ p) (e i) (e j) = _
    rw [← metric_bilinear, he, dotProduct_smul, smul_eq_mul]
    have h : (e i).ofLp ⬝ᵥ (e j).ofLp = ⟪e j, e i⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [h, e.inner_eq_ite]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  · rw [metric_quadratic]
    exact hc _ hy v

/-- Comparison before taking square roots. The power is the covariant
rank, with one entry for the scalar array when `d = 0`. -/
theorem tensor_comparison_sq (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : 1 ≤ Λ) (hc : Comparison g χ Λ) (hp : p ∈ χ.source)
    (U : Tensor (TangentSpace I p) 0 d) :
    let b := coordinateBasis hχ hp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let A : EuclideanSpace ℝ (Tensor.Index (Fin 3) 0 d) := WithLp.toLp 2 (Tensor.components b 0 d U)
    Λ⁻¹ ^ d * ‖A‖ ^ 2 ≤ hg.tensorNorm U ^ 2 ∧ hg.tensorNorm U ^ 2 ≤ Λ ^ d * ‖A‖ ^ 2 := by
  obtain ⟨e, l, he, hl⟩ := coordinate_diagonal hg hχ hp hc
  have hb := (hg.gram_in_chart hχ hp e.toBasis).trans he
  have hΛ' := zero_lt_one.trans_le hΛ
  have h := diagonal_comparison (L := hg.flat p) (hg.symm p) hb hΛ' hl U
  have hn := (mul_nonneg (pow_nonneg (inv_nonneg.mpr hΛ'.le) _) (sq_nonneg _)).trans h.1
  dsimp only
  rw [coordinate_array_isometry hχ hp _ e U, IsRiemannian.tensorNorm, Tensor.metricNorm,
    Real.sq_sqrt hn]
  exact h

private theorem half_powers (hΛ : 0 < Λ) (d : ℕ) :
    Λ ^ (-((d:ℝ) / 2)) = (√Λ)⁻¹ ^ d ∧ Λ ^ ((d:ℝ) / 2) = √Λ ^ d := by
  rw [Real.rpow_neg hΛ.le, Real.rpow_div_two_eq_sqrt _ hΛ.le, Real.rpow_natCast, inv_pow]
  exact ⟨rfl, rfl⟩

/-- The intrinsic and ordinary Euclidean coordinate lengths at the same
base point, for any covariant rank. -/
theorem tensor_comparison (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : 1 ≤ Λ) (hc : Comparison g χ Λ) (hp : p ∈ χ.source)
    (U : Tensor (TangentSpace I p) 0 d) :
    let b := coordinateBasis hχ hp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let A : EuclideanSpace ℝ (Tensor.Index (Fin 3) 0 d) := WithLp.toLp 2 (Tensor.components b 0 d U)
    Λ ^ (-((d:ℝ) / 2)) * ‖A‖ ≤ hg.tensorNorm U ∧
      hg.tensorNorm U ≤ Λ ^ ((d:ℝ) / 2) * ‖A‖ := by
  intro b A
  have hΛ' := zero_lt_one.trans_le hΛ
  obtain ⟨hl,hu⟩ := tensor_comparison_sq hg hχ hΛ hc hp U
  rw [(half_powers hΛ' d).1, (half_powers hΛ' d).2]
  constructor
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [mul_pow, pow_right_comm, inv_pow, Real.sq_sqrt hΛ'.le]
    exact hl
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, pow_right_comm, Real.sq_sqrt hΛ'.le]
    exact hu

/-- For a Riemannian metric the chart determinant is positive on the
target, so no absolute value is needed. -/
theorem density_eq_sqrt_det (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    {y : X} (hy : y ∈ χ.target) :
    (MetricCoordinates.fromAtlas hχ).density (EuclideanSpace.basisFun (Fin 3) ℝ) g y =
      √(metricMatrix χ g y).det := by
  unfold MetricCoordinates.density
  rw [MetricCoordinates.fromAtlas_form hχ g hy]
  obtain ⟨x,hx,rfl⟩ := χ.surjOn hy
  rw [density_chart hg hχ hx, gram_metricMatrix]

theorem determinant_comparison (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    (hΛ : 1 ≤ Λ) (hc : Comparison g χ Λ) {y : X} (hy : y ∈ χ.target) :
    Λ ^ (-(3 / 2 : ℝ)) ≤ √(metricMatrix χ g y).det ∧
      √(metricMatrix χ g y).det ≤ Λ ^ (3 / 2 : ℝ) := by
  have hr := half_powers (zero_lt_one.trans_le hΛ) 3
  norm_num only [Nat.cast_ofNat] at hr
  rw [hr.1, hr.2, ← density_eq_sqrt_det hg hχ hy]
  exact density_bounds hg hχ hΛ hc y hy

/-- Borel volume in a single chart, without a boundedness or ellipticity
hypothesis on the metric entries. -/
theorem volume_chart_sqrt_det [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (hg : IsRiemannian I g) (hχ : χ ∈ maximalAtlas I ∞ M)
    {A : Set M} (hA : MeasurableSet A) (hs : A ⊆ χ.source) :
    volumeMeasure hg A = ∫⁻ y in χ '' A, ENNReal.ofReal (√(metricMatrix χ g y).det) := by
  rw [volumeMeasure, hg.volumeMeasure_chart _ (MetricCoordinates.fromAtlas hχ) hA hs]
  apply lintegral_congr_ae
  have hsub : χ '' A ⊆ χ.target := image_subset_iff.mpr (fun x hx => χ.map_source (hs hx))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    (ae_restrict_mem χ.open_target.measurableSet)] with y hy
  exact congrArg ENNReal.ofReal (density_eq_sqrt_det hg hχ hy)

end Curvature.Harmonic
