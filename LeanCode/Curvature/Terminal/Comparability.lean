import Curvature.Calculus.MatrixNorm
import Curvature.Harmonic.Flatten.Comparison
import Curvature.Measure.Coarea.FoliationChart.Volume
import Curvature.Restart.BallSupremum
import Curvature.Terminal.Derivatives
import Curvature.Terminal.Setting

/-!
# Comparability in the terminal harmonic ball

Lemma `st:terminal-all:comparability`. The supremum bound in `H²(B₃)` makes the coordinate metric
close to the identity. The matrix of the observer metric in the frame `(T,∂₁,∂₂,∂₃)` is
`diag(1,g)`, so an ambient covariant tensor is comparable with its components.
-/

open Filter MeasureTheory Metric Module Set IsManifold Matrix
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal

open Calculus.ProductDerivative (Component)
open DivCurl (TimeOrientation MaximalVacuum)
open Harmonic (X)
open Sobolev (axis)
open Weighted (unweightedNorm vol)

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The constant `c_S = max{1, √2 c_{3,2} A}` of the ball `B₃`. -/
def supremumConstant : ℝ := max 1 (Restart.BallSupremum.constant 3)

/-- The threshold `η₁ = (4c_S)⁻¹`. -/
def threshold : ℝ := (4 * supremumConstant)⁻¹

/-- The constant `c_* = 2¹²(1+c_S)`. -/
def comparisonConstant : ℝ := 2 ^ 12 * (1 + supremumConstant)

theorem one_le_supremum : 1 ≤ supremumConstant := le_max_left _ _

theorem threshold_pos : 0 < threshold :=
  inv_pos.mpr (mul_pos (by norm_num) (one_pos.trans_le one_le_supremum))

theorem comparison_large : 2 ^ 13 ≤ comparisonConstant := by
  unfold comparisonConstant
  linarith [one_le_supremum]

section Matrices

variable {A : Matrix (Fin 3) (Fin 3) ℝ}

/-- The quadratic form of a matrix within `1/4` of the identity. -/
theorem form_bounds (h : ‖A - 1‖ ≤ 1/4) (ξ : X) :
    1/2 * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ A *ᵥ ξ.ofLp ∧ ξ.ofLp ⬝ᵥ A *ᵥ ξ.ofLp ≤ 2 * ‖ξ‖ ^ 2 := by
  have hq := abs_le.mp (Harmonic.Flatten.quadratic_error h ξ)
  have he : ξ.ofLp ⬝ᵥ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ξ.ofLp = ‖ξ‖ ^ 2 := by
    rw [one_mulVec,EuclideanSpace.real_norm_sq_eq,dotProduct]
    simp only [sq]
  rw [he] at hq
  constructor <;> nlinarith [hq.1,hq.2,sq_nonneg ‖ξ‖]

/-- The inverse of a matrix within `1/4` of the identity. -/
theorem inverse_bound (hA : IsUnit A.det) (h : ‖A - 1‖ ≤ 1/4) :
    ‖A⁻¹ - 1‖ ≤ 4/3 * ‖A - 1‖ := by
  have he : A⁻¹ - 1 = -(A - 1) - (A⁻¹ - 1) * (A - 1) := by
    rw [mul_sub,sub_mul,sub_mul,nonsing_inv_mul A hA]
    simp only [mul_one,one_mul]
    abel
  have hn : ‖A⁻¹ - 1‖ ≤ ‖A - 1‖ + ‖A⁻¹ - 1‖ * ‖A - 1‖ := by
    conv_lhs => rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add_right (norm_mul_le _ _) _
  nlinarith [norm_nonneg (A⁻¹ - 1),mul_le_mul_of_nonneg_left h (norm_nonneg (A⁻¹ - 1))]

theorem det_bounds (hs : A.IsSymm) (h : ‖A - 1‖ ≤ 1/4) : 1/8 ≤ A.det ∧ A.det ≤ 8 := by
  have hb := (positive_matrix_bounds hs (m := 1/2) (M := 2) (by norm_num) (by norm_num)
    (form_bounds h)).2.1
  norm_num at hb ⊢
  exact hb

theorem entry_sum (A : Matrix (Fin 3) (Fin 3) ℝ) : ‖A‖ ≤ ∑ i : Fin 3 × Fin 3, ‖A i.1 i.2‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  rw [frobenius_norm_sq,← Fintype.sum_prod_type (f := fun i : Fin 3 × Fin 3 => A i.1 i.2 ^ 2)]
  refine Eq.trans_le ?_ (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
  exact Finset.sum_congr rfl fun i _ => (sq_abs _).symm

end Matrices

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold 𝓘(ℝ,X) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} {h : MaximalVacuum (E := X) g j T o}
    {χ : OpenPartialHomeomorph M X}

section Frame

variable (h) (hc : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) {p : M} (hp : p ∈ χ.source)

/-- The matrix of the observer metric in the frame `(T,∂₁,∂₂,∂₃)`. -/
def observerMatrix : Matrix Slot Slot ℝ := Matrix.of fun a b =>
  h.ambient.observerFlat (h.unit p) (chartFrame (j := j) (T := T) hc hp a)
    (chartFrame (j := j) (T := T) hc hp b)

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem observerMatrix_zero : observerMatrix h hc hp 0 0 = 1 := by
  rw [observerMatrix,Matrix.of_apply,h.ambient.observerFlat_apply,chartFrame,Fin.cons_zero,h.unit]
  norm_num

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem observerMatrix_mixed (i : Fin 3) : observerMatrix h hc hp 0 i.succ = 0 ∧
    observerMatrix h hc hp i.succ 0 = 0 := by
  have hn (u) : g (j p) (mfderiv 𝓘(ℝ,X) J j p u) (T p) = 0 :=
    (h.ambient.symm _ _ _).trans (h.normal p u)
  constructor
  · rw [observerMatrix,Matrix.of_apply,h.ambient.observerFlat_apply,chartFrame,Fin.cons_zero,
      Fin.cons_succ,h.normal,hn,mul_zero,add_zero]
  · rw [observerMatrix,Matrix.of_apply,h.ambient.observerFlat_apply,chartFrame,Fin.cons_zero,
      Fin.cons_succ,hn,mul_zero,zero_mul,add_zero]

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem observerMatrix_spatial (i k : Fin 3) : observerMatrix h hc hp i.succ k.succ =
    metric (g := g) (j := j) χ (χ p) i k := by
  have hn (u) : g (j p) (mfderiv 𝓘(ℝ,X) J j p u) (T p) = 0 :=
    (h.ambient.symm _ _ _).trans (h.normal p u)
  rw [observerMatrix,Matrix.of_apply,h.ambient.observerFlat_apply,chartFrame,Fin.cons_succ,
    Fin.cons_succ,hn,hn,mul_zero,add_zero]
  have hb (l : Fin 3) : Initial.basis l = (axis l : X) := by simp [Initial.basis,axis]
  refine (Atlas.coefficients_apply hc hp (inducedField 𝓘(ℝ,X) J j g) (Initial.basis i)
    (Initial.basis k)).symm.trans ?_
  rw [hb,hb]
  rfl

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem observerMatrix_form (v : EuclideanSpace ℝ Slot) :
    v.ofLp ⬝ᵥ observerMatrix h hc hp *ᵥ v.ofLp = v 0 ^ 2 +
      (WithLp.toLp 2 fun i : Fin 3 => v i.succ : X).ofLp ⬝ᵥ
        metric (g := g) (j := j) χ (χ p) *ᵥ (WithLp.toLp 2 fun i : Fin 3 => v i.succ : X).ofLp := by
  simp only [dotProduct,mulVec,Fin.sum_univ_succ (n := 3),observerMatrix_zero,
    (observerMatrix_mixed h hc hp _).1,(observerMatrix_mixed h hc hp _).2,observerMatrix_spatial]
  simp [sq]

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem observerMatrix_bounds (hm : ‖metric (g := g) (j := j) χ (χ p) - 1‖ ≤ 1/4)
    (v : EuclideanSpace ℝ Slot) :
    1/2 * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ observerMatrix h hc hp *ᵥ v.ofLp ∧
      v.ofLp ⬝ᵥ observerMatrix h hc hp *ᵥ v.ofLp ≤ 2 * ‖v‖ ^ 2 := by
  have hb := form_bounds hm (WithLp.toLp 2 fun i : Fin 3 => v i.succ)
  have hn : ‖v‖ ^ 2 = v 0 ^ 2 + ‖(WithLp.toLp 2 fun i : Fin 3 => v i.succ : X)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  rw [observerMatrix_form,hn]
  constructor <;> nlinarith [hb.1,hb.2,sq_nonneg (v 0)]

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem observerMatrix_posDef (hm : ‖metric (g := g) (j := j) χ (χ p) - 1‖ ≤ 1/4) :
    (observerMatrix h hc hp).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext a b
    exact h.ambient.observerFlat_symm (h.unit p) _ _
  · have hb := (observerMatrix_bounds h hc hp hm (WithLp.toLp 2 v)).1
    have hv' : (WithLp.toLp 2 v : EuclideanSpace ℝ Slot) ≠ 0 := fun h0 =>
      hv (congrArg WithLp.ofLp h0)
    rw [star_trivial]
    exact lt_of_lt_of_le (by positivity) hb

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
include h in
/-- The vectors `(T,∂₁,∂₂,∂₃)` are independent. -/
theorem chartFrame_independent (hm : ‖metric (g := g) (j := j) χ (χ p) - 1‖ ≤ 1/4) :
    LinearIndependent ℝ (chartFrame (j := j) (T := T) hc hp) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hq : v ⬝ᵥ observerMatrix h hc hp *ᵥ v = 0 := by
    have he : v ⬝ᵥ observerMatrix h hc hp *ᵥ v = h.ambient.observerFlat (h.unit p)
        (∑ a, v a • chartFrame (j := j) (T := T) hc hp a)
        (∑ b, v b • chartFrame (j := j) (T := T) hc hp b) := by
      simp only [dotProduct,mulVec,observerMatrix,Matrix.of_apply,map_sum,map_smul,
        LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [h.ambient.observerFlat_symm (h.unit p) (chartFrame hc hp a)]
      ring
    rw [he,hv,map_zero]
  have hb := (observerMatrix_bounds h hc hp hm (WithLp.toLp 2 v)).1
  have h0 : (WithLp.toLp 2 v : EuclideanSpace ℝ Slot) = 0 := by
    change 1/2 * _ ≤ v ⬝ᵥ observerMatrix h hc hp *ᵥ v at hb
    rw [hq] at hb
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm (by linarith) (sq_nonneg _)))
  exact fun a => congrFun (congrArg WithLp.ofLp h0) a

/-- The Euclidean length of the components in the frame `(T,∂₁,∂₂,∂₃)`. -/
def componentLength {q : ℕ} (U : Tensor (TangentSpace J (j p)) 0 q) : ℝ :=
  letI := tangent_finite J (j p)
  magnitude fun a : Fin q → Slot =>
    Tensor.covariantEquiv _ q U (chartFrame (j := j) (T := T) hc hp ∘ a)

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
/-- The comparison of an ambient covariant tensor with its components. -/
theorem tensor_square (hm : ‖metric (g := g) (j := j) χ (χ p) - 1‖ ≤ 1/4) {q : ℕ}
    (U : Tensor (TangentSpace J (j p)) 0 q) :
    ((2:ℝ) ^ q)⁻¹ * componentLength (T := T) hc hp U ^ 2 ≤ h.ambient.observerNorm (h.unit p) U ^ 2 ∧
      h.ambient.observerNorm (h.unit p) U ^ 2 ≤
        (2:ℝ) ^ q * componentLength (T := T) hc hp U ^ 2 := by
  letI := tangent_finite J (j p)
  have hd : Fintype.card Slot = finrank ℝ (TangentSpace J (j p)) :=
    (Fintype.card_fin 4).trans h.ambient_dim.symm
  let e : Basis Slot ℝ (TangentSpace J (j p)) :=
    basisOfLinearIndependentOfCardEqFinrank (chartFrame_independent h hc hp hm) hd
  have he (a) : e a = chartFrame (j := j) (T := T) hc hp a :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) a
  have hs : h.ambient.observerNorm (h.unit p) U ^ 2 = MetricMatrix.squared
      (observerMatrix h hc hp) fun a => Tensor.covariantEquiv _ q U
        (chartFrame (j := j) (T := T) hc hp ∘ a) := by
    rw [IsLorentzian.observerNorm,MetricMatrix.norm_sq e _ (h.ambient.observerFlat_symm _)
      fun v hv => h.ambient.observer_positive (h.unit p) hv]
    congr 1
    · ext a b
      simp only [Matrix.of_apply,he,observerMatrix]
    · funext a
      rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply]
      exact congrArg _ (funext fun k => he (a k))
  have hl : componentLength (T := T) hc hp U ^ 2 = ∑ a : Fin q → Slot,
      Tensor.covariantEquiv _ q U (chartFrame (j := j) (T := T) hc hp ∘ a) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hs,hl]
  have hb := MatrixNorm.squared_bounds (observerMatrix_posDef h hc hp hm) (a := 1/2) (b := 2)
    (by norm_num) (observerMatrix_bounds h hc hp hm) fun a : Fin q → Slot =>
      Tensor.covariantEquiv _ q U (chartFrame (j := j) (T := T) hc hp ∘ a)
  rwa [one_div,inv_pow,inv_inv] at hb

omit [IsManifold 𝓘(ℝ,X) ∞ M] in
theorem tensor_comparison (hm : ‖metric (g := g) (j := j) χ (χ p) - 1‖ ≤ 1/4) {q : ℕ}
    (U : Tensor (TangentSpace J (j p)) 0 q) :
    (2:ℝ) ^ (-(q:ℝ)/2) * componentLength (T := T) hc hp U ≤ h.ambient.observerNorm (h.unit p) U ∧
      h.ambient.observerNorm (h.unit p) U ≤
        (2:ℝ) ^ ((q:ℝ)/2) * componentLength (T := T) hc hp U := by
  obtain ⟨h₁,h₂⟩ := tensor_square h hc hp hm U
  have hn : 0 ≤ h.ambient.observerNorm (h.unit p) U := Real.sqrt_nonneg _
  have hl : 0 ≤ componentLength (T := T) hc hp U := Real.sqrt_nonneg _
  have ha : ((2:ℝ) ^ ((q:ℝ)/2)) ^ 2 = 2 ^ q := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
    norm_num
  have hb : ((2:ℝ) ^ (-(q:ℝ)/2)) ^ 2 = (2 ^ q)⁻¹ := by
    rw [neg_div,Real.rpow_neg (by norm_num),inv_pow,ha]
  constructor
  · refine le_of_sq_le_sq ?_ hn
    rwa [mul_pow,hb]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow,ha]

end Frame

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {m : ℕ} {η : ℝ}

omit [T2Space M] in
/-- The supremum bound `|g - I| ≤ c_S η` on the ball `B₃`. -/
theorem metric_supremum (S : Setting h χ m η) {x : X} (hx : x ∈ ball (0:X) 3) :
    ‖metric (g := g) (j := j) χ x - 1‖ ≤ supremumConstant * η := by
  let f := difference (metric (g := g) (j := j) χ)
  have hs := metric_smooth h χ S.chart
  have hb : (Weighted.ball 3 : Set X) = ball 0 3 := ball_eq 3
  have hsub : (Weighted.ball 3 : Set X) ⊆ χ.target :=
    hb.le.trans (ball_subset_closedBall.trans S.target)
  have hm (i) : Weighted.MemSobolev (Weighted.ball 3) 2 fun x => f x i :=
    mem_scalar χ.open_target S.target (hs i) 2
  have hH : H 2 3 f ≤ ENNReal.ofReal η :=
    (self_le_add_right _ _).trans ((self_le_add_right _ _).trans S.small)
  have hR : ∑ i, (unweightedNorm (Weighted.ball 3) 2 fun x => f x i).toReal ≤ η := by
    rw [← ENNReal.toReal_sum fun i _ => (hm i).2.ne]
    exact ENNReal.toReal_le_of_le_ofReal S.positive.le hH
  have hc := Restart.BallSupremum.constant_nonneg (R := 3) (by norm_num)
  calc
    _ ≤ ∑ i : Pair, ‖(metric (g := g) (j := j) χ x - 1) i.1 i.2‖ := entry_sum _
    _ ≤ ∑ i : Pair, Restart.BallSupremum.constant 3 *
        (unweightedNorm (Weighted.ball 3) 2 fun x => f x i).toReal :=
      Finset.sum_le_sum fun i _ => Restart.BallSupremum.pointwise (c := 0) (R := 3) (by norm_num)
        (hm i) ((hs i).continuousOn.mono hsub) hb.ge hx
    _ ≤ Restart.BallSupremum.constant 3 * η := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hR hc
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) S.positive.le

omit [T2Space M] in
/-- For `η ≤ η₁` the metric is within `1/4` of the identity. -/
theorem metric_near (S : Setting h χ m η) (hη : η ≤ threshold) {x : X} (hx : x ∈ ball (0:X) 3) :
    ‖metric (g := g) (j := j) χ x - 1‖ ≤ 1/4 := by
  refine (metric_supremum S hx).trans ?_
  have hc : 0 < supremumConstant := one_pos.trans_le one_le_supremum
  refine (mul_le_mul_of_nonneg_left hη hc.le).trans (le_of_eq ?_)
  rw [threshold]
  field_simp

omit [T2Space M] in
/-- The size of the curvature in the coordinates of the chart, as an integral over `B₃`. -/
theorem ambient_integral (ht : closedBall (0:X) 3 ⊆ χ.target)
    (hc : χ ∈ maximalAtlas 𝓘(ℝ,X) ∞ M) (a : ℕ) : ambientSize h χ a 3 ^ 2 =
    ∫⁻ y in ball (0:X) 3, ‖h.WLength a (χ.symm y)‖ₑ ^ 2 *
      ENNReal.ofReal √(metric (g := g) (j := j) χ y).det := by
  let A := patch χ 3
  let F : M → ℝ≥0∞ := fun p => ‖h.WLength a p‖ₑ ^ 2
  have hF : Measurable F := (h.continuous_WLength a).measurable.enorm.pow_const 2
  have hA : MeasurableSet A :=
    (χ.continuousOn.isOpen_inter_preimage χ.open_source isOpen_ball).measurableSet
  have hA' : MeasurableSet (α := h.spatial.spatialSpace b₀) A := h.spatial.spatialVolume_borel b₀ hA
  have hb : ball (0:X) 3 ⊆ χ.target := ball_subset_closedBall.trans ht
  have h₁ : ambientSize h χ a 3 ^ 2 = ∫⁻ p in A, F p ∂h.spatial.volumeMeasure b₀ := by
    have he : ambientSize h χ a 3 ^ 2 = ∫⁻ p in A, F p ∂h.spatial.spatialVolume b₀ := by
      rw [ambientSize,IsRiemannian.scalarLp,Spatial.extendedNorm]
      simpa using eLpNorm_nnreal_pow_eq_lintegral (f := h.WLength a)
        (μ := (h.spatial.spatialVolume b₀).restrict A) (p := 2) two_ne_zero
    rw [he,← lintegral_indicator hA',← lintegral_indicator hA]
    exact h.spatial.lintegral_spatialVolume b₀ (hF.indicator hA)
  have hi : (MetricCoordinates.fromAtlas hc).invFun '' A = ball (0:X) 3 := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2
    · exact fun hy => ⟨χ.symm y,⟨χ.map_target (hb hy),by
        change χ (χ.symm y) ∈ ball 0 3
        rwa [χ.right_inv (hb hy)]⟩,χ.right_inv (hb hy)⟩
  rw [h₁,DensityChart.lintegral_patch (X := (MetricCoordinates.fromAtlas hc).weighted b₀
    h.spatial.toSmoothMetric) (h.spatial.toSmoothMetric.volumeMeasure_restrict b₀
      (MetricCoordinates.fromAtlas hc)) hF hA (show A ⊆ χ.source from inter_subset_left)]
  change ∫⁻ y in (MetricCoordinates.fromAtlas hc).invFun '' A, _ = _
  rw [hi]
  refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
  change F (χ.symm y) * ENNReal.ofReal ((MetricCoordinates.fromAtlas hc).density b₀ _ y) = _
  rw [Coarea.density_formula b₀ h.spatial hc (hb hy),Harmonic.gram_metricMatrix]

/-- The components of `C = (∂_l g_ij, k_ij)`: 27 first derivatives and nine entries of k. -/
def componentEquiv : (Pair × Fin 3) ⊕ Pair ≃ Component where
  toFun := Sum.elim (fun i => .metric i.2 i.1.1 i.1.2) fun i => .second i.1 i.2
  invFun
    | .metric l a b => .inl ((a,b),l)
    | .second a b => .inr (a,b)
  left_inv i := by rcases i with ⟨⟨a,b⟩,l⟩ | ⟨a,b⟩ <;> rfl
  right_inv i := by cases i <;> rfl

instance : Fintype Component := Fintype.ofEquiv _ componentEquiv

omit [T2Space M] in
/-- The bound `‖C‖_{H¹(B₃)} ≤ 3η`. -/
theorem connection_size (S : Setting h χ m η) :
    H 1 3 (component (metric (g := g) (j := j) χ) (second h χ)) ≤ ENNReal.ofReal (3 * η) := by
  let A := metric (g := g) (j := j) χ
  let k := second h χ
  have hs := metric_smooth h χ S.chart
  have hb : (Weighted.ball 3 : Set X) = ball 0 3 := ball_eq 3
  have hsub : (Weighted.ball 3 : Set X) ⊆ χ.target :=
    hb.le.trans (ball_subset_closedBall.trans S.target)
  have hsm (i : Pair) : ContDiffOn ℝ 2 (fun x => difference A x i) (Weighted.ball 3) :=
    ((hs i).mono hsub).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hd (i : Pair) (l : Fin 3) : unweightedNorm (Weighted.ball 3) 1
      (fun x => component A k x (.metric l i.1 i.2)) ≤
        unweightedNorm (Weighted.ball 3) 2 fun x => difference A x i := by
    refine Eq.trans_le ?_ (partial_norm_le (s := 1) (n := 2) (hsm i) l le_rfl)
    refine (size_congr ?_ fun x hx => ?_).symm
    · exact Weighted.classical_localSobolev
        (((hsm i).fderiv_of_isOpen (Weighted.ball 3).isOpen (by norm_num)).clm_apply
          contDiffOn_const)
    · have hA : DifferentiableAt ℝ A x :=
        ((Harmonic.smooth_metricMatrix h.spatial S.chart).contDiffAt
          (χ.open_target.mem_nhds (hsub hx))).differentiableAt (by simp)
      refine Eq.trans ?_ (RicciCoordinates.part_coord hA l i.1 i.2)
      change fderiv ℝ (fun y => A y i.1 i.2 - (1 : Block) i.1 i.2) x (axis l) = _
      rw [fderiv_sub_const]
      rfl
  have hH : H 1 3 (component A k) ≤ 3 * Xsize h χ 0 3 := by
    rw [H,← Equiv.sum_comp componentEquiv,Fintype.sum_sum_type,Fintype.sum_prod_type]
    calc
      _ ≤ (∑ i : Pair, 3 * unweightedNorm (Weighted.ball 3) 2 fun x => difference A x i) +
          3 * ∑ i : Pair, unweightedNorm (Weighted.ball 3) 1 fun x => matrix k x i := by
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
        · refine (Finset.sum_le_sum fun l _ => hd i l).trans (le_of_eq ?_)
          simp
        · exact le_mul_of_one_le_left zero_le (by norm_num)
      _ = _ := by
        rw [← Finset.mul_sum,← mul_add]
        rfl
  refine hH.trans ((mul_le_mul_right ((self_le_add_right _ _).trans S.small) 3).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]

omit [T2Space M] in
/-- The bound `‖r‖_{L²(B₃)} ≤ c_* η` for the sum over the 256 components. -/
theorem curvature_size (S : Setting h χ m η) (hη : η ≤ threshold) :
    L 2 3 (curvature h χ) ≤ ENNReal.ofReal (comparisonConstant * η) := by
  have hb : (Weighted.ball 3 : Set X) = ball 0 3 := ball_eq 3
  have ha (a : RIndex) : eLpNorm (fun x => curvature h χ x a) 2 (vol (Weighted.ball 3)) ≤
      8 * ambientSize h χ 0 3 := by
    apply Weighted.le_of_sq_eNorm
    rw [Weighted.eLpNorm_two_sq,mul_pow,ambient_integral S.target S.chart,hb,
      ← lintegral_const_mul' _ _ (by norm_num)]
    refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
    have hy' : y ∈ χ.target := S.target (ball_subset_closedBall hy)
    have hm := metric_near S hη hy
    have hdet := (det_bounds (Harmonic.metricMatrix_two h.spatial S.chart |>.symm y hy') hm).1
    obtain ⟨p,hp,rfl⟩ := χ.surjOn hy'
    rw [χ.left_inv hp]
    have hc := (tensor_square h S.chart hp hm (h.W 0 p)).1
    have hr : curvature h χ (χ p) a ^ 2 ≤ componentLength (T := T) S.chart hp (h.W 0 p) ^ 2 := by
      letI := tangent_finite J (j p)
      rw [componentLength,magnitude,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Eq.trans_le ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
      rw [curvature_apply h χ S.chart hp a,h.W_apply]
      rfl
    have hq : curvature h χ (χ p) a ^ 2 ≤
        64 * (h.WLength 0 p ^ 2 * √(metric (g := g) (j := j) χ (χ p)).det) := by
      have hd : 1/4 ≤ √(metric (g := g) (j := j) χ (χ p)).det :=
        Real.le_sqrt_of_sq_le ((by norm_num : (1/4:ℝ)^2 ≤ 1/8).trans hdet)
      have hW : 0 ≤ h.WLength 0 p ^ 2 := sq_nonneg _
      have hc' : componentLength (T := T) S.chart hp (h.W 0 p) ^ 2 ≤ 16 * h.WLength 0 p ^ 2 := by
        change ((2:ℝ) ^ 4)⁻¹ * _ ≤ h.WLength 0 p ^ 2 at hc
        norm_num at hc
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hd hW]
    have he (r : ℝ) : ‖r‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
    rw [he,he,← ENNReal.ofReal_mul (sq_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hq).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
    norm_num
  have hs : ambientSize h χ 0 3 ≤ ENNReal.ofReal η := (self_le_add_left _ _).trans S.small
  calc
    _ ≤ ∑ _a : RIndex, 8 * ENNReal.ofReal η :=
      Finset.sum_le_sum fun a _ => (ha a).trans (mul_le_mul_right hs 8)
    _ = ENNReal.ofReal (2048 * η) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,← mul_assoc]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith [comparison_large]) S.positive.le)

omit [T2Space M] in
/-- **Lemma** `st:terminal-all:comparability`. The metric is comparable with the Euclidean one at
every point of `B₃`, the coordinate data are small, and every ambient covariant tensor is comparable
with its components in the frame `(T,∂₁,∂₂,∂₃)`, also in rank zero. -/
theorem comparability (S : Setting h χ m η) (hη : η ≤ threshold) :
    (∀ x ∈ ball (0:X) 3, (∀ ξ : X,
        1/2 * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ metric (g := g) (j := j) χ x *ᵥ ξ.ofLp ∧
          ξ.ofLp ⬝ᵥ metric (g := g) (j := j) χ x *ᵥ ξ.ofLp ≤ 2 * ‖ξ‖ ^ 2) ∧
      ‖(metric (g := g) (j := j) χ x)⁻¹ - 1‖ ≤ comparisonConstant * η ∧
      comparisonConstant⁻¹ ≤ √(metric (g := g) (j := j) χ x).det ∧
      √(metric (g := g) (j := j) χ x).det ≤ comparisonConstant) ∧
    H 1 3 (component (metric (g := g) (j := j) χ) (second h χ)) ≤ ENNReal.ofReal (3 * η) ∧
    L 2 3 (curvature h χ) ≤ ENNReal.ofReal (comparisonConstant * η) ∧
    ∀ {p : M} (hp : p ∈ χ.source), χ p ∈ ball (0:X) 3 → ∀ {q : ℕ}
      (U : Tensor (TangentSpace J (j p)) 0 q),
      (2:ℝ) ^ (-(q:ℝ)/2) * componentLength (T := T) S.chart hp U ≤
          h.ambient.observerNorm (h.unit p) U ∧
        h.ambient.observerNorm (h.unit p) U ≤
          (2:ℝ) ^ ((q:ℝ)/2) * componentLength (T := T) S.chart hp U := by
  refine ⟨fun x hx => ?_,connection_size S,curvature_size S hη,
    fun hp hx _ U => tensor_comparison h S.chart hp (metric_near S hη hx) U⟩
  have hm := metric_near S hη hx
  have hx' : x ∈ χ.target := S.target (ball_subset_closedBall hx)
  have hM := Harmonic.metricMatrix_two h.spatial S.chart
  have hd := det_bounds (hM.symm x hx') hm
  have hl := comparison_large
  have hc : 1 ≤ supremumConstant := one_le_supremum
  refine ⟨form_bounds hm,?_,?_,?_⟩
  · refine (inverse_bound (isUnit_iff_ne_zero.mpr (by linarith [hd.1])) hm).trans ?_
    have hs := metric_supremum S hx
    have hη' := S.positive
    unfold comparisonConstant
    nlinarith [mul_pos hη' (one_pos.trans_le hc)]
  · refine (inv_anti₀ (by norm_num) (show (4:ℝ) ≤ comparisonConstant by linarith)).trans ?_
    exact Real.le_sqrt_of_sq_le ((by norm_num : ((4:ℝ)⁻¹)^2 ≤ 1/8).trans hd.1)
  · refine Real.sqrt_le_iff.mpr ⟨by linarith,hd.2.trans ?_⟩
    nlinarith

end Curvature.Terminal
