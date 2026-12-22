import Curvature.Measure.ChartDensity.Slice
import Curvature.Measure.CoordinateDensity
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Induced area and volume comparisons

Lemma `st:fm093-2:density`. The area of a surface with the induced metric has the
Gram determinant of any chart as its density. Two metrics that differ by a factor `a²`
have areas that differ by at most the same factor. The last lemma splits a volume into
the area of two vectors and the height of the third.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

/-- Coefficients of a nonnegative planar quadratic form. -/
theorem planar_psd {p q r : ℝ} (h : ∀ x y : ℝ, 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2) :
    0 ≤ p ∧ 0 ≤ r ∧ q ^ 2 ≤ p * r := by
  refine ⟨by simpa using h 1 0,by simpa using h 0 1,?_⟩
  have hd := discrim_le_zero (a := p) (b := 2 * q) (c := r) fun x => by
    have := h x 1
    linarith
  rw [discrim] at hd
  linarith

/-- The square expansion of a symmetric form on two vectors. -/
theorem planar_form {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ u v, B u v = B v u) (u v : V) (x y : ℝ) :
    B u u * x ^ 2 + 2 * B u v * x * y + B v v * y ^ 2 = B (x • u + y • v) (x • u + y • v) := by
  simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  rw [hs v u]
  ring

section Chart

variable {F E M S : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- The Gram matrix `(dY)* g dY` of a map of a planar set. -/
def areaMatrix (g : BilinearField 𝓘(ℝ,E) M) (Y : F → M) (U : Set F)
    (b : OrthonormalBasis (Fin 2) ℝ F) (y : F) : Matrix (Fin 2) (Fin 2) ℝ :=
  .of fun a c => g (Y y) (mfderivWithin 𝓘(ℝ,F) 𝓘(ℝ,E) Y U y (b a))
    (mfderivWithin 𝓘(ℝ,F) 𝓘(ℝ,E) Y U y (b c))

omit [FiniteDimensional ℝ F] in
theorem areaMatrix_det {g : BilinearField 𝓘(ℝ,E) M} (hs : ∀ x u v, g x u v = g x v u)
    (Y : F → M) (U : Set F) (b : OrthonormalBasis (Fin 2) ℝ F) (y : F) :
    let D := mfderivWithin 𝓘(ℝ,F) 𝓘(ℝ,E) Y U y
    (areaMatrix g Y U b y).det = g (Y y) (D (b 0)) (D (b 0)) * g (Y y) (D (b 1)) (D (b 1)) -
      g (Y y) (D (b 0)) (D (b 1)) ^ 2 := by
  intro D
  rw [Matrix.det_fin_two]
  change g (Y y) (D (b 0)) (D (b 0)) * g (Y y) (D (b 1)) (D (b 1)) -
    g (Y y) (D (b 0)) (D (b 1)) * g (Y y) (D (b 1)) (D (b 0)) = _
  rw [hs _ (D (b 1)) (D (b 0)),sq]

omit [FiniteDimensional ℝ F] in
theorem areaMatrix_nonneg {g : BilinearField 𝓘(ℝ,E) M} (hs : ∀ x u v, g x u v = g x v u)
    (hp : ∀ x u, 0 ≤ g x u u) (Y : F → M) (U : Set F) (b : OrthonormalBasis (Fin 2) ℝ F)
    (y : F) : 0 ≤ (areaMatrix g Y U b y).det := by
  rw [areaMatrix_det hs]
  have h := (planar_psd fun p q => by
    rw [planar_form (hs (Y y)) (mfderivWithin 𝓘(ℝ,F) 𝓘(ℝ,E) Y U y (b 0))
      (mfderivWithin 𝓘(ℝ,F) 𝓘(ℝ,E) Y U y (b 1))]
    exact hp _ _).2.2
  exact sub_nonneg.mpr h

variable [MeasurableSpace F] [BorelSpace F] [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ,F) ∞ S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] {g : BilinearField 𝓘(ℝ,E) M} {j : S → M}

/-- The area in a surface chart is `√det((dY)* g dY)` times Lebesgue measure. -/
theorem chart_area (hs : ∀ x u v, g x u v = g x v u) (hp : ∀ x u, 0 ≤ g x u u)
    (b : OrthonormalBasis (Fin 2) ℝ F) (hj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) 1 j)
    (hh : IsRiemannian 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) 𝓘(ℝ,E) j g))
    (χ : MetricCoordinates 𝓘(ℝ,F) S) {A : Set S} (hA : MeasurableSet A) (hχ : A ⊆ χ.target) :
    hh.toSmoothMetric.volumeMeasure b A = ∫⁻ y in χ.invFun '' A,
      ENNReal.ofReal √(areaMatrix g (j ∘ χ.toFun) χ.source b y).det := by
  rw [hh.toSmoothMetric.volumeMeasure_chart b χ hA hχ]
  have hi : χ.invFun '' A = χ.source ∩ χ.toFun ⁻¹' A :=
    (χ.toPartialEquiv.symm.image_eq_target_inter_inv_preimage hχ)
  have hm : MeasurableSet (χ.invFun '' A) := by
    have h₁ : Measurable (χ.source.restrict χ.toFun) :=
      (continuousOn_iff_continuous_restrict.mp χ.parametrization.continuousOn).measurable
    have h₂ : MeasurableSet χ.source := χ.source_measurable
    have h₃ := h₂.subtype_image (h₁ hA)
    rwa [Set.restrict_eq,Set.preimage_comp,Subtype.image_preimage_coe,← hi] at h₃
  refine setLIntegral_congr_fun hm fun y hy => ?_
  rw [hi] at hy
  have hd : mfderivWithin 𝓘(ℝ,F) 𝓘(ℝ,E) (j ∘ χ.toFun) χ.source y =
      (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) j (χ.toFun y)).comp (χ.paramD y) :=
    mfderiv_comp_mfderivWithin y (hj.mdifferentiable (by simp) _)
      (χ.parametrization.mdifferentiableOn (by simp) y hy.1) (χ.source_unique y hy.1).uniqueMDiffWithinAt
  have he : Chart.gram (χ.form (inducedField 𝓘(ℝ,F) 𝓘(ℝ,E) j g) y) b.toBasis =
      areaMatrix g (j ∘ χ.toFun) χ.source b y := by
    ext i k
    rw [Chart.gram_apply,areaMatrix,Matrix.of_apply,hd]
    simp only [OrthonormalBasis.coe_toBasis]
    rfl
  change ENNReal.ofReal √|(Chart.gram (χ.form (inducedField 𝓘(ℝ,F) 𝓘(ℝ,E) j g) y) b.toBasis).det| = _
  rw [he,abs_of_nonneg (areaMatrix_nonneg hs hp _ _ _ _)]

end Chart

/-- Monotonicity of the determinant for nonnegative planar quadratic forms. -/
theorem planar_det_le {p q r u v w c : ℝ}
    (h0 : ∀ x y : ℝ, 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2)
    (h : ∀ x y : ℝ, p * x ^ 2 + 2 * q * x * y + r * y ^ 2 ≤
      c * (u * x ^ 2 + 2 * v * x * y + w * y ^ 2)) :
    p * r - q ^ 2 ≤ c ^ 2 * (u * w - v ^ 2) := by
  obtain ⟨hp,hr,hq⟩ := planar_psd h0
  obtain ⟨hP,hR,hQ⟩ := planar_psd (p := c * u - p) (q := c * v - q) (r := c * w - r) fun x y => by
    have := h x y
    linarith
  set P := c * u - p
  set Q := c * v - q
  set R := c * w - r
  have hs : (2 * (q * Q)) ^ 2 ≤ (p * R + r * P) ^ 2 := by
    have h1 : q ^ 2 * Q ^ 2 ≤ p * r * (P * R) := mul_le_mul hq hQ (sq_nonneg _) (mul_nonneg hp hr)
    nlinarith [sq_nonneg (p * R - r * P)]
  have ha := abs_le_of_sq_le_sq' hs (add_nonneg (mul_nonneg hp hR) (mul_nonneg hr hP))
  have he : c ^ 2 * (u * w - v ^ 2) = p * r - q ^ 2 + (P * R - Q ^ 2) +
      (p * R + r * P - 2 * (q * Q)) := by
    simp only [P,Q,R]
    ring
  rw [he]
  linarith [ha.2]

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- The Euclidean metric. -/
def flat : BilinearField 𝓘(ℝ,X) X := fun _ => (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ)

section Comparison

open CoordinateDensity (Comparable)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {g : BilinearField 𝓘(ℝ,X) X} {a : ℝ}

omit [FiniteDimensional ℝ F] in
/-- The area density for `a⁻² δ ≤ g ≤ a² δ` lies between `a⁻²` and `a²` times the Euclidean
density of the same map. -/
theorem area_comparison (ha : 1 ≤ a) (hs : ∀ x u v, g x u v = g x v u) (h : Comparable g (a ^ 2))
    (Y : F → X) (U : Set F) (b : OrthonormalBasis (Fin 2) ℝ F) (y : F) :
    (a ^ 2)⁻¹ * √(areaMatrix flat Y U b y).det ≤ √(areaMatrix g Y U b y).det ∧
      √(areaMatrix g Y U b y).det ≤ a ^ 2 * √(areaMatrix flat Y U b y).det := by
  have hp : 0 < a ^ 2 := by positivity
  have hf (x : X) (u v : TangentSpace 𝓘(ℝ,X) x) : flat x u v = flat x v u :=
    real_inner_comm (F := X) v u
  have hn (x : X) (u : TangentSpace 𝓘(ℝ,X) x) : flat x u u = ‖(show X from u)‖ ^ 2 :=
    real_inner_self_eq_norm_sq (F := X) u
  let D := mfderivWithin 𝓘(ℝ,F) 𝓘(ℝ,X) Y U y
  have h₀ (x : X) (u : TangentSpace 𝓘(ℝ,X) x) : 0 ≤ g x u u :=
    (mul_nonneg (inv_pos.mpr hp).le (sq_nonneg _)).trans (h x u).1
  have h₁ : (areaMatrix g Y U b y).det ≤ (a ^ 2) ^ 2 * (areaMatrix flat Y U b y).det := by
    rw [areaMatrix_det hs,areaMatrix_det hf]
    refine planar_det_le (fun p q => ?_) fun p q => ?_
    · rw [planar_form (hs (Y y))]
      exact h₀ _ _
    · rw [planar_form (hs (Y y)),planar_form (hf (Y y)),hn]
      exact (h (Y y) _).2
  have h₂ : (areaMatrix flat Y U b y).det ≤ (a ^ 2) ^ 2 * (areaMatrix g Y U b y).det := by
    rw [areaMatrix_det hs,areaMatrix_det hf]
    refine planar_det_le (fun p q => ?_) fun p q => ?_
    · rw [planar_form (hf (Y y)),hn]
      positivity
    · rw [planar_form (hs (Y y)),planar_form (hf (Y y)),hn]
      exact (inv_mul_le_iff₀ hp).mp (h (Y y) (p • D (b 0) + q • D (b 1))).1
  constructor
  · rw [inv_mul_le_iff₀ hp,← Real.sqrt_sq hp.le,← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h₂
  · conv_rhs => rw [← Real.sqrt_sq hp.le,← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h₁

/-- The same comparison for the areas of a set in a surface chart. -/
theorem area_measures [MeasurableSpace F] [BorelSpace F] {S : Type*} [TopologicalSpace S]
    [ChartedSpace F S] [IsManifold 𝓘(ℝ,F) ∞ S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] {j : S → X} (hg : IsRiemannian 𝓘(ℝ,X) g) (ha : 1 ≤ a)
    (h : Comparable g (a ^ 2)) (b : OrthonormalBasis (Fin 2) ℝ F)
    (hj : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,X) 1 j)
    (hh : IsRiemannian 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) 𝓘(ℝ,X) j g))
    (he : IsRiemannian 𝓘(ℝ,F) (inducedField 𝓘(ℝ,F) 𝓘(ℝ,X) j flat))
    (χ : MetricCoordinates 𝓘(ℝ,F) S) {A : Set S} (hA : MeasurableSet A) (hχ : A ⊆ χ.target) :
    ENNReal.ofReal (a ^ 2)⁻¹ * he.toSmoothMetric.volumeMeasure b A ≤
        hh.toSmoothMetric.volumeMeasure b A ∧
      hh.toSmoothMetric.volumeMeasure b A ≤
        ENNReal.ofReal (a ^ 2) * he.toSmoothMetric.volumeMeasure b A := by
  have hp : 0 < a ^ 2 := by positivity
  have hs (x : X) (u v : TangentSpace 𝓘(ℝ,X) x) : flat x u v = flat x v u :=
    real_inner_comm (F := X) v u
  have hn (x : X) (u : TangentSpace 𝓘(ℝ,X) x) : 0 ≤ flat x u u :=
    real_inner_self_nonneg (F := X)
  have h₀ (x : X) (u : TangentSpace 𝓘(ℝ,X) x) : 0 ≤ g x u u :=
    (mul_nonneg (inv_pos.mpr hp).le (sq_nonneg _)).trans (h x u).1
  rw [chart_area hg.symm h₀ b hj hh χ hA hχ,chart_area hs hn b hj he χ hA hχ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor <;> refine lintegral_mono fun y => ?_
  · rw [← ENNReal.ofReal_mul (inv_pos.mpr hp).le]
    exact ENNReal.ofReal_le_ofReal (area_comparison ha hg.symm h _ _ b y).1
  · rw [← ENNReal.ofReal_mul hp.le]
    exact ENNReal.ofReal_le_ofReal (area_comparison ha hg.symm h _ _ b y).2

/-- The volume density is between `a⁻³` and `a³`. -/
theorem volume_comparison (ha : 1 ≤ a) (hs : ∀ x u v, g x u v = g x v u)
    (h : Comparable g (a ^ 2)) (x : X) :
    (a ^ 3)⁻¹ ≤ CoordinateDensity.density g x ∧ CoordinateDensity.density g x ≤ a ^ 3 := by
  have hp := zero_lt_one.trans_le ha
  have h := (CoordinateDensity.matrix_bounds hs (one_le_pow₀ ha) h x).1
  have h₁ : ((a ^ 2 : ℝ)) ^ (((3:ℕ):ℝ) / 2) = a ^ 3 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,← Real.rpow_natCast]
    norm_num
  have h₂ : ((a ^ 2 : ℝ)) ^ (-((3:ℕ):ℝ) / 2) = (a ^ 3)⁻¹ := by
    rw [neg_div,Real.rpow_neg (by positivity),h₁]
  rwa [h₁,h₂] at h

end Comparison

/-- The graph of a function of two variables. -/
def graph (Y : R₂ → ℝ) (y : R₂) : X := !₂[y 0,y 1,Y y]

/-- The area density of a Euclidean graph. -/
theorem graph_area {O : Set R₂} (hO : IsOpen O) {Y : R₂ → ℝ} (hY : ContDiffOn ℝ ∞ Y O)
    {y : R₂} (hy : y ∈ O) :
    √(areaMatrix flat (graph Y) O (EuclideanSpace.basisFun (Fin 2) ℝ) y).det =
      √(1 + ‖fderiv ℝ Y y‖ ^ 2) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd : HasFDerivAt Y (fderiv ℝ Y y) y :=
    ((hY.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hc (i : Fin 2) : HasFDerivAt (fun z : R₂ => z i) (EuclideanSpace.proj i : R₂ →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj i : R₂ →L[ℝ] ℝ).hasFDerivAt
  let D : R₂ →L[ℝ] X := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0,EuclideanSpace.proj 1,fderiv ℝ Y y])
  have hg : HasFDerivAt (graph Y) D y := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp y (hasFDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    exacts [hc 0,hc 1,hd]
  have hD : mfderivWithin 𝓘(ℝ,R₂) 𝓘(ℝ,X) (graph Y) O y = D := by
    rw [mfderivWithin_eq_fderivWithin,fderivWithin_of_isOpen hO hy,hg.fderiv]
  have hf (x : X) (u v : TangentSpace 𝓘(ℝ,X) x) : flat x u v = flat x v u :=
    real_inner_comm (F := X) v u
  have hv (u v : R₂) : flat (graph Y y) (D u) (D v) =
      u 0 * v 0 + u 1 * v 1 + fderiv ℝ Y y u * fderiv ℝ Y y v := by
    change ⟪D u,D v⟫ = _
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    change v 0 * u 0 + v 1 * u 1 + fderiv ℝ Y y v * fderiv ℝ Y y u = _
    ring
  have hn : ‖fderiv ℝ Y y‖ ^ 2 = fderiv ℝ Y y (e 0) ^ 2 + fderiv ℝ Y y (e 1) ^ 2 := by
    let w := (InnerProductSpace.toDual ℝ R₂).symm (fderiv ℝ Y y)
    have hw (i : Fin 2) : fderiv ℝ Y y (e i) = w i := by
      rw [← InnerProductSpace.toDual_symm_apply]
      have h := EuclideanSpace.inner_single_right i (1:ℝ) w
      rw [one_mul] at h
      rw [EuclideanSpace.basisFun_apply]
      exact h
    rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ R₂).symm (fderiv ℝ Y y),
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,hw,hw]
  have he : (areaMatrix flat (graph Y) O e y).det = flat (graph Y y) (D (e 0)) (D (e 0)) *
      flat (graph Y y) (D (e 1)) (D (e 1)) - flat (graph Y y) (D (e 0)) (D (e 1)) ^ 2 := by
    rw [areaMatrix_det hf]
    simp only [hD]
    rfl
  rw [he,hv,hv,hv,hn]
  congr 1
  simp [e]
  ring

/-- The volume of three vectors is the area of two of them times the length of the
projection of the third to the orthogonal complement of their span. -/
theorem volume_split {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : OrthonormalBasis (Fin 3) ℝ V) (v₁ v₂ v₃ : V) :
    |b.toBasis.det ![v₁,v₂,v₃]| = √(‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁,v₂⟫ ^ 2) *
      ‖(Submodule.span ℝ {v₁,v₂})ᗮ.starProjection v₃‖ := by
  set K := Submodule.span ℝ {v₁,v₂}
  set w := Kᗮ.starProjection v₃
  obtain ⟨α,β,h⟩ := Submodule.mem_span_pair.mp (K.starProjection_apply_mem v₃)
  have h₃ : v₃ = α • v₁ + β • v₂ + w := by
    rw [h]
    exact (K.starProjection_add_starProjection_orthogonal v₃).symm
  have hw (u : V) (hu : u ∈ K) : ⟪u,w⟫ = 0 := (Kᗮ.starProjection_apply_mem v₃) u hu
  have h₁ := hw v₁ (Submodule.subset_span (by simp))
  have h₂ := hw v₂ (Submodule.subset_span (by simp))
  let M := b.toBasis.toMatrix ![v₁,v₂,v₃]
  have hM (i k : Fin 3) : (M.transpose * M) i k = ⟪![v₁,v₂,v₃] i,![v₁,v₂,v₃] k⟫ := by
    rw [Matrix.mul_apply,← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M,Matrix.transpose_apply,Basis.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      b.repr_apply_apply]
    rw [real_inner_comm]
  have hd : b.toBasis.det ![v₁,v₂,v₃] ^ 2 =
      (‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - ⟪v₁,v₂⟫ ^ 2) * ‖w‖ ^ 2 := by
    have hs : b.toBasis.det ![v₁,v₂,v₃] ^ 2 = (M.transpose * M).det := by
      rw [Matrix.det_mul,Matrix.det_transpose,Basis.det_apply,sq]
    rw [hs,Matrix.det_fin_three]
    simp only [hM]
    have a₁ : ⟪v₁,v₃⟫ = α * ‖v₁‖ ^ 2 + β * ⟪v₁,v₂⟫ := by
      rw [h₃,inner_add_right,inner_add_right,h₁,inner_smul_right,inner_smul_right,
        real_inner_self_eq_norm_sq,add_zero]
    have a₂ : ⟪v₂,v₃⟫ = α * ⟪v₁,v₂⟫ + β * ‖v₂‖ ^ 2 := by
      rw [h₃,inner_add_right,inner_add_right,h₂,inner_smul_right,inner_smul_right,
        real_inner_self_eq_norm_sq,add_zero,real_inner_comm]
    have a₃ : ⟪v₃,v₃⟫ = α * ⟪v₁,v₃⟫ + β * ⟪v₂,v₃⟫ + ‖w‖ ^ 2 := by
      have hv : ⟪w,v₃⟫ = ‖w‖ ^ 2 := by
        rw [h₃,inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
          real_inner_comm v₁ w,real_inner_comm v₂ w,h₁,h₂,real_inner_self_eq_norm_sq]
        ring
      calc ⟪v₃,v₃⟫ = ⟪α • v₁ + β • v₂ + w,v₃⟫ := by rw [← h₃]
        _ = _ := by rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hv]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
      Matrix.tail_cons]
    rw [real_inner_comm v₁ v₂,real_inner_comm v₁ v₃,real_inner_comm v₂ v₃,a₃,a₁,a₂,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    ring
  rw [← Real.sqrt_sq (abs_nonneg _),sq_abs,hd,Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

end Curvature.Optical.Buffer
