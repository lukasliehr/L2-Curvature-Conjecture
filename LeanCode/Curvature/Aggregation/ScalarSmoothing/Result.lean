import Curvature.Aggregation.ScalarSmoothing.SliceBound

/-!
# Smoothing one common spatial test

Lemma `opt:physical`. Let `φ` be a kernel, `0 < S ≤ 1`, `ℓ_j = 2^{-j}` for `0 ≤ j ≤ n`, and let `G`
and `B_j` be continuous on `[0,S] × ℝ³` with continuous spatial derivatives and zero for large
`|x|`. With `G_j(t,x) = ∫φ(z)G(t,x-ℓ_jz) dz`,
`‖max_j|G_j|‖₂² + ∑_jℓ_j²‖D_xG_j‖₂² ≤ C‖G‖₂²` and
`∑_j|∫B_j conj(G-G_j)| ≤ C(∑_jℓ_j²‖D_xB_j‖₂²)^{1/2}‖G‖₂`, where `C` depends only on `φ`.
The regularity and the support of `G_j` are `Kernel.average_space` and `Kernel.average_support`.
The estimates are the integrals in `t` of the estimates on the slices.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal ComplexConjugate
noncomputable section

namespace Curvature.Aggregation.ScalarSmoothing

open Angular (Space)
open SpectralSum (SpaceC1 closedSlab mem_closedSlab spaceD cartSlope slabMeasure unitVec
  cartSlope_sq cartSlope_nonneg)

variable {S : ℝ} {f : ℝ × Space → ℂ}

/-- The field vanishes for large `|x|`. -/
def SpaceBounded (S : ℝ) (f : ℝ × Space → ℂ) : Prop :=
  ∃ R : ℝ, ∀ x : ℝ × Space, x.1 ∈ Icc 0 S → R < ‖x.2‖ → f x = 0

theorem SpaceBounded.slice (hf : SpaceBounded S f) {t : ℝ} (ht : t ∈ Icc 0 S) :
    HasCompactSupport fun y => f (t,y) := Kernel.slice_compact hf.choose_spec ht

theorem slabMeasure_eq (S : ℝ) :
    slabMeasure S = ((volume : Measure ℝ).prod volume).restrict (closedSlab S) := by
  rw [slabMeasure,closedSlab,← Measure.prod_restrict,Measure.restrict_univ]

theorem slab_measurable {E : Type*} [NormedAddCommGroup E] {g : ℝ × Space → E}
    [SecondCountableTopologyEither (ℝ × Space) E] (hg : ContinuousOn g (closedSlab S)) :
    AEStronglyMeasurable g (slabMeasure S) := by
  rw [slabMeasure_eq]
  exact hg.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

/-- `‖f‖₂²` as an integral over the slices. -/
theorem norm_sq_slices {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {g : ℝ × Space → ε}
    (hg : AEStronglyMeasurable g (slabMeasure S)) :
    eLpNorm g 2 (slabMeasure S) ^ 2 = ∫⁻ t in Icc 0 S, ∫⁻ y, ‖g (t,y)‖ₑ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (f := g) (μ := slabMeasure S) two_ne_zero
  norm_num at h
  rw [h,slabMeasure,lintegral_prod _ (hg.enorm.pow_const 2)]

theorem slope_measurable (hf : SpaceC1 S f) :
    AEStronglyMeasurable (cartSlope f) (slabMeasure S) := by
  refine slab_measurable (continuousOn_finsetSum _ fun i _ => ?_).sqrt
  exact ((hf.derivative.clm_apply continuousOn_const).norm.pow 2)

/-- `ℓ²‖D_xf‖₂²` as an integral over the slices. -/
theorem slope_slices (hf : SpaceC1 S f) (j : ℕ) :
    ENNReal.ofReal (len j ^ 2) * eLpNorm (cartSlope f) 2 (slabMeasure S) ^ 2 =
      ∫⁻ t in Icc 0 S, ENNReal.ofReal (len j ^ 2) *
        ∫⁻ y, ∑ i, ‖fderiv ℝ (fun y => f (t,y)) y (unitVec i)‖ₑ ^ 2 := by
  rw [norm_sq_slices (slope_measurable hf),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => congrArg _ (lintegral_congr fun y => ?_)
  rw [Real.enorm_of_nonneg (cartSlope_nonneg _ _),← ENNReal.ofReal_pow (cartSlope_nonneg _ _),
    cartSlope_sq,ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rfl

theorem slope_slices_measurable (hf : SpaceC1 S f) (j : ℕ) :
    AEMeasurable (fun t => ENNReal.ofReal (len j ^ 2) *
      ∫⁻ y, ∑ i, ‖fderiv ℝ (fun y => f (t,y)) y (unitVec i)‖ₑ ^ 2)
      (volume.restrict (Icc 0 S)) := by
  refine AEMeasurable.const_mul ?_ _
  have h : AEMeasurable (fun x : ℝ × Space => ∑ i, ‖spaceD f x (unitVec i)‖ₑ ^ 2)
      ((volume.restrict (Icc 0 S)).prod volume) :=
    Finset.aemeasurable_fun_sum _ fun i _ => ((slab_measurable
      (hf.derivative.clm_apply continuousOn_const)).enorm.pow_const 2)
  exact h.lintegral_prod_right'

namespace Kernel

variable (K : Kernel) {G : ℝ × Space → ℂ} {C : ℝ}

theorem average_C1 (hG : SpaceC1 S G) (hG₀ : SpaceBounded S G) (r : ℝ) :
    SpaceC1 S (K.average r G) := (K.average_space hG hG₀.choose_spec).1

theorem average_bounded (hG₀ : SpaceBounded S G) (j : ℕ) :
    SpaceBounded S (K.average (len j) G) :=
  ⟨_,K.average_support hG₀.choose_spec (len_mem j)⟩

/-- `‖max_j|G_j|‖₂² ≤ C‖G‖₂²`. -/
theorem maximum_bound (h : ∀ (n : ℕ) (g : Space → ℂ), Continuous g → HasCompactSupport g →
      ∫⁻ x, (⨆ j ∈ Finset.range n, ‖K.slice (len j) g x‖ₑ) ^ 2 ≤
        ENNReal.ofReal C * ∫⁻ x, ‖g x‖ₑ ^ 2)
    (n : ℕ) (hG : SpaceC1 S G) (hG₀ : SpaceBounded S G) :
    eLpNorm (fun x => ⨆ j ∈ Finset.range n, ‖K.average (len j) G x‖ₑ) 2 (slabMeasure S) ^ 2 ≤
      ENNReal.ofReal C * eLpNorm G 2 (slabMeasure S) ^ 2 := by
  have hm : AEMeasurable (fun x => ⨆ j ∈ Finset.range n, ‖K.average (len j) G x‖ₑ)
      (slabMeasure S) := AEMeasurable.biSup _ (Finset.countable_toSet _) fun j _ =>
    (slab_measurable (K.average_C1 hG hG₀ (len j)).continuousOn).enorm
  rw [norm_sq_slices hm.aestronglyMeasurable,norm_sq_slices (slab_measurable hG.continuousOn),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  simp only [average_slice,enorm_eq_self]
  exact h n (fun y => G (t,y)) (hG.slice ht).continuous (hG₀.slice ht)

variable {K}

/-- `∑_jℓ_j²‖D_xG_j‖₂² ≤ C‖G‖₂²`. -/
theorem ScaleBound.slope_bound (h : K.ScaleBound C) (hC : 0 ≤ C) (n : ℕ) (hG : SpaceC1 S G)
    (hG₀ : SpaceBounded S G) : ∑ j ∈ Finset.range n, ENNReal.ofReal (len j ^ 2) *
      eLpNorm (cartSlope (K.average (len j) G)) 2 (slabMeasure S) ^ 2 ≤
        ENNReal.ofReal C * eLpNorm G 2 (slabMeasure S) ^ 2 := by
  have hA (j : ℕ) := K.average_C1 hG hG₀ (len j)
  rw [Finset.sum_congr rfl fun j _ => slope_slices (hA j) j,
    ← lintegral_finsetSum' _ fun j _ => slope_slices_measurable (hA j) j,
    norm_sq_slices (slab_measurable hG.continuousOn),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
  simp only [average_slice]
  exact h.slope hC n (hG.slice ht) (hG₀.slice ht)

/-- A continuous field with bounded support is integrable on the slab. -/
theorem _root_.Curvature.Aggregation.ScalarSmoothing.SpaceBounded.integrable {f : ℝ × Space → ℂ}
    (hf : ContinuousOn f (closedSlab S)) (hf₀ : SpaceBounded S f) :
    Integrable f (slabMeasure S) := by
  obtain ⟨R,hR⟩ := hf₀
  have hc : IsCompact (Icc 0 S ×ˢ closedBall (0 : Space) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have h₁ : IntegrableOn f (Icc 0 S ×ˢ closedBall (0 : Space) R) (volume.prod volume) :=
    (hf.mono (prod_mono_right (subset_univ _))).integrableOn_compact hc
  rw [slabMeasure_eq]
  refine h₁.of_forall_sdiff_eq_zero (measurableSet_Icc.prod MeasurableSet.univ) fun x hx => ?_
  refine hR x hx.1.1 (not_le.mp fun h => hx.2 ⟨hx.1.1,by simpa using h⟩)

/-- `∑_j|∫B_j conj(G-G_j)| ≤ (∑_jℓ_j²‖D_xB_j‖₂²)^{1/2}(C‖G‖₂²)^{1/2}`. -/
theorem ScaleBound.pairing_bound (h : K.ScaleBound C) (hC : 0 ≤ C) (n : ℕ) (hG : SpaceC1 S G)
    (hG₀ : SpaceBounded S G) {B : ℕ → ℝ × Space → ℂ}
    (hB : ∀ j ∈ Finset.range n, SpaceC1 S (B j) ∧ SpaceBounded S (B j)) :
    ∑ j ∈ Finset.range n, ‖∫ x, B j x * conj (G x - K.average (len j) G x) ∂slabMeasure S‖ₑ ≤
      (∑ j ∈ Finset.range n, ENNReal.ofReal (len j ^ 2) *
        eLpNorm (cartSlope (B j)) 2 (slabMeasure S) ^ 2) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal C * eLpNorm G 2 (slabMeasure S) ^ 2) ^ (1 / 2 : ℝ) := by
  have hA (j : ℕ) := K.average_C1 hG hG₀ (len j)
  have hi (j) (hj : j ∈ Finset.range n) : Integrable
      (fun x => B j x * conj (G x - K.average (len j) G x)) (slabMeasure S) := by
    refine SpaceBounded.integrable ((hB j hj).1.continuousOn.mul
      (Complex.continuous_conj.comp_continuousOn (hG.continuousOn.sub (hA j).continuousOn))) ?_
    obtain ⟨R,hR⟩ := (hB j hj).2
    exact ⟨R,fun x hx h => (congrArg (· * _) (hR x hx h)).trans (zero_mul _)⟩
  have h₁ (j) (hj : j ∈ Finset.range n) :
      ‖∫ x, B j x * conj (G x - K.average (len j) G x) ∂slabMeasure S‖ₑ ≤
        ∫⁻ t in Icc 0 S, ‖∫ y, B j (t,y) * conj (G (t,y) - K.average (len j) G (t,y))‖ₑ := by
    have h₂ := integral_prod _ (hi j hj)
    exact (congrArg _ h₂).trans_le (enorm_integral_le_lintegral_enorm _)
  have h₃ (j) (hj : j ∈ Finset.range n) : AEMeasurable (fun t =>
      ‖∫ y, B j (t,y) * conj (G (t,y) - K.average (len j) G (t,y))‖ₑ)
        (volume.restrict (Icc 0 S)) := (hi j hj).1.integral_prod_right'.enorm
  have h₄ : AEMeasurable (fun t => ENNReal.ofReal C * ∫⁻ y, ‖G (t,y)‖ₑ ^ 2)
      (volume.restrict (Icc 0 S)) :=
    ((slab_measurable hG.continuousOn).enorm.pow_const 2).lintegral_prod_right'.const_mul _
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← lintegral_finsetSum' _ h₃,
    Finset.sum_congr rfl fun j hj => slope_slices (hB j hj).1 j,
    ← lintegral_finsetSum' _ fun j hj => slope_slices_measurable (hB j hj).1 j,
    norm_sq_slices (slab_measurable hG.continuousOn),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' measurableSet_Icc fun t ht => ?_).trans
    (ENNReal.lintegral_mul_norm_pow_le (Finset.aemeasurable_fun_sum _ fun j hj =>
      slope_slices_measurable (hB j hj).1 j) h₄ (by norm_num) (by norm_num) (by norm_num))
  simp only [average_slice]
  exact h.pairing hC n (hG.slice ht) (hG₀.slice ht) (b := fun j y => B j (t,y))
    fun j hj => ⟨(hB j hj).1.slice ht,(hB j hj).2.slice ht⟩

end Kernel

/-- **Lemma `opt:physical`.** The two estimates with one constant, which depends only on the
kernel. -/
theorem Kernel.smoothing (K : Kernel) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ℝ) (n : ℕ) (G : ℝ × Space → ℂ)
    (B : ℕ → ℝ × Space → ℂ), 0 < S → S ≤ 1 → SpaceC1 S G → SpaceBounded S G →
    (∀ j ∈ Finset.range (n + 1), SpaceC1 S (B j) ∧ SpaceBounded S (B j)) →
    eLpNorm (fun x => ⨆ j ∈ Finset.range (n + 1), ‖K.average (len j) G x‖ₑ) 2 (slabMeasure S) ^ 2 +
        ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) *
          eLpNorm (cartSlope (K.average (len j) G)) 2 (slabMeasure S) ^ 2 ≤
      ENNReal.ofReal C * eLpNorm G 2 (slabMeasure S) ^ 2 ∧
    ∑ j ∈ Finset.range (n + 1),
        ‖∫ x, B j x * conj (G x - K.average (len j) G x) ∂slabMeasure S‖ₑ ≤
      ENNReal.ofReal C * (∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (len j ^ 2) *
        eLpNorm (cartSlope (B j)) 2 (slabMeasure S) ^ 2) ^ (1 / 2 : ℝ) *
          eLpNorm G 2 (slabMeasure S) := by
  obtain ⟨C₁,hC₁,h₁⟩ := K.exists_scaleBound
  obtain ⟨C₂,hC₂,h₂⟩ := K.slice_maximal
  have hs := Real.sqrt_nonneg C₁
  refine ⟨C₂ + C₁ + √C₁,by positivity,fun S n G B _ _ hG hG₀ hB => ⟨?_,?_⟩⟩
  · calc _ ≤ ENNReal.ofReal C₂ * eLpNorm G 2 (slabMeasure S) ^ 2 +
          ENNReal.ofReal C₁ * eLpNorm G 2 (slabMeasure S) ^ 2 :=
          add_le_add (K.maximum_bound h₂ _ hG hG₀) (h₁.slope_bound hC₁ _ hG hG₀)
      _ = ENNReal.ofReal (C₂ + C₁) * eLpNorm G 2 (slabMeasure S) ^ 2 := by
          rw [ENNReal.ofReal_add hC₂ hC₁,add_mul]
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  · refine (h₁.pairing_bound hC₁ _ hG hG₀ hB).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg hC₁ (by norm_num),← Real.sqrt_eq_rpow]
    norm_num
    rw [mul_left_comm,mul_assoc]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

end Curvature.Aggregation.ScalarSmoothing
