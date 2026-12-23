import Curvature.Measure.Mollifier.Product
import Curvature.ProductSlab.Background
import Curvature.Restart.Completed.Spaces.Arrays
import Curvature.Sobolev.Homogeneous

/-!
# Multiplication on the homogeneous space

For `st:homrestart:distributional:lapse`. The space `H` consists of the `L⁶` classes on `ℝ³` with a
weak gradient in `L²`, with the gradient norm. It is a separable Hilbert space, the compact smooth
functions are dense and `‖g‖₆ ≤ 4‖g‖_H`. A smooth real function `m` with `|m| ≤ 1` and `∂m ∈ L³`
acts on `H` with norm at most `1 + 4‖∂m‖₃`, by the weak product rule and Hölder's inequality. The
target can be real or complex.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology Curvature.Sobolev.Homogeneous

noncomputable section

namespace Curvature.ProductSlab.Impulse

open Sobolev Sobolev.Homogeneous
open Restart.Completed (arr arrE arrE_apply)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [FiniteDimensional ℝ E]

section Space

variable (𝕜) in
/-- The class of a compact smooth function in the homogeneous space. -/
def testClass (φ : Test E) : DotH1 𝕜 E := equivalence 𝕜 E (ι 𝕜 φ)

theorem testClass_value (φ : Test E) :
    ((testClass 𝕜 φ).value : Domain 3 → E) =ᵐ[volume] φ := by
  rw [testClass,DotH1.value_equivalence,J_ι]
  exact testValue_ae 𝕜 φ

theorem testClass_gradient (φ : Test E) :
    ((testClass 𝕜 φ).gradient : Domain 3 → Gradient 3 E) =ᵐ[volume] classicalGradient φ := by
  have h : (testClass 𝕜 φ).gradient = testGradient 𝕜 φ :=
    congrArg Subtype.val ((equivalence 𝕜 E).symm_apply_apply (ι 𝕜 φ))
  rw [h]
  exact testGradient_ae 𝕜 φ

/-- Compact smooth functions are dense. -/
theorem testClass_dense : DenseRange (testClass 𝕜 (E := E)) :=
  (equivalence 𝕜 E).surjective.denseRange.comp (ι_dense 𝕜) (equivalence 𝕜 E).continuous

variable (𝕜 E) in
/-- The gradient is an isometry into `L²`. -/
def gradientIso : DotH1 𝕜 E →ₗᵢ[𝕜] Gradients E :=
  ⟨(gradientClosure 𝕜 E).subtype.comp (toCompletion 𝕜 E).toLinearMap,fun _ => rfl⟩

theorem gradientIso_apply (u : DotH1 𝕜 E) : gradientIso 𝕜 E u = u.gradient := rfl

theorem gradient_sub (u v : DotH1 𝕜 E) : (u - v).gradient = u.gradient - v.gradient :=
  map_sub (gradientIso 𝕜 E) u v

/-- The homogeneous space is separable. -/
instance : SeparableSpace (DotH1 𝕜 E) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  haveI : SecondCountableTopology (Gradients E) := inferInstance
  exact (gradientIso 𝕜 E).isometry.isEmbedding.secondCountableTopology.to_separableSpace

/-- The Sobolev bound with constant `4`. -/
theorem value_le_four (u : DotH1 𝕜 E) : ‖u.value‖ ≤ 4 * ‖u‖ := by
  refine u.value_bound.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact div_le_self (by norm_num) (Real.one_le_sqrt.mpr (by norm_num))

theorem value_add (u v : DotH1 𝕜 E) : (u + v).value = u.value + v.value := rfl

theorem value_smul (c : 𝕜) (u : DotH1 𝕜 E) : (c • u).value = c • u.value := rfl

theorem value_injective : Function.Injective (DotH1.value (𝕜 := 𝕜) (E := E)) :=
  Subtype.val_injective

theorem ext_ae {u v : DotH1 𝕜 E} (h : (u.value : Domain 3 → E) =ᵐ[volume] v.value) : u = v :=
  value_injective (Lp.ext h)

end Space

section Product

/-- The array with the entries `a_j e`. -/
def spread (a : Gradient 3 ℝ) (e : E) : Gradient 3 E := WithLp.toLp 2 fun j => a j • e

omit [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [FiniteDimensional ℝ E] in
theorem spread_norm (a : Gradient 3 ℝ) (e : E) : ‖spread a e‖ = ‖a‖ * ‖e‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    change ‖a j • e‖ ^ 2 = _
    rw [norm_smul,mul_pow]

omit [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [FiniteDimensional ℝ E] in
theorem spread_continuous : Continuous fun z : Gradient 3 ℝ × E => spread z.1 z.2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    ((PiLp.continuous_apply 2 _ j).comp continuous_fst).smul continuous_snd)

/-- The gradient `m∂u + ∂m u` of a product. -/
def productGradient (m : Domain 3 → ℝ) (u : Domain 3 → E) (U : Domain 3 → Gradient 3 E)
    (x : Domain 3) : Gradient 3 E := m x • U x + spread (arr (fderiv ℝ m x)) (u x)

/-- Smooth functions with `|m| ≤ 1` and `∂m ∈ L³`. -/
structure Multiplier (m : Domain 3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ m
  bound : ∀ x, |m x| ≤ 1
  slope : eLpNorm (fun x => arr (fderiv ℝ m x)) 3 volume < ⊤

variable {m : Domain 3 → ℝ}

theorem arr_continuous (hm : ContDiff ℝ ∞ m) : Continuous fun x => arr (fderiv ℝ m x) :=
  (arrE 3 ℝ).continuous.comp (hm.continuous_fderiv (by simp))

omit [InnerProductSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E] [FiniteDimensional ℝ E] in
/-- Hölder's inequality with `1/2 = 1/3 + 1/6` for the array `∂m u`. -/
theorem spread_two (hm : ContDiff ℝ ∞ m) {u : Domain 3 → E} (hu : AEStronglyMeasurable u volume) :
    eLpNorm (fun x => spread (arr (fderiv ℝ m x)) (u x)) 2 volume ≤
      eLpNorm (fun x => arr (fderiv ℝ m x)) 3 volume * eLpNorm u 6 volume := by
  have he : (2:ℝ≥0∞)⁻¹ = 3⁻¹ + 6⁻¹ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have h := Background.holder he (arr_continuous hm).aestronglyMeasurable.norm hu.norm
  rw [eLpNorm_norm,eLpNorm_norm] at h
  refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (.of_forall fun x => ?_))) h
  rw [spread_norm,norm_mul,norm_norm,norm_norm]

variable (hm : Multiplier m)
include hm

theorem Multiplier.product_mem (u : DotH1 𝕜 E) :
    MemLp (productGradient m u.value u.gradient) 2 volume ∧
      eLpNorm (productGradient m u.value u.gradient) 2 volume ≤ ENNReal.ofReal ‖u‖ +
        eLpNorm (fun x => arr (fderiv ℝ m x)) 3 volume * ENNReal.ofReal ‖u.value‖ := by
  have h₁ : AEStronglyMeasurable (fun x => m x • u.gradient x) volume :=
    hm.smooth.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have h₂ : AEStronglyMeasurable (fun x => spread (arr (fderiv ℝ m x)) (u.value x)) volume :=
    spread_continuous.comp_aestronglyMeasurable
      ((arr_continuous hm.smooth).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable _))
  have h₃ : eLpNorm (fun x => m x • u.gradient x) 2 volume ≤ ENNReal.ofReal ‖u‖ := by
    rw [← u.norm_gradient,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_mono fun x => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm.bound x)
  have h₄ := spread_two hm.smooth (Lp.aestronglyMeasurable u.value)
  have h₅ : eLpNorm u.value 6 volume = ENNReal.ofReal ‖u.value‖ := by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [h₅] at h₄
  have h := (eLpNorm_add_le h₁ h₂ one_le_two).trans (add_le_add h₃ h₄)
  exact ⟨⟨h₁.add h₂,h.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top hm.slope ENNReal.ofReal_lt_top⟩)⟩,h⟩

theorem Multiplier.exists_product (u : DotH1 𝕜 E) : ∃ w : DotH1 𝕜 E,
    (w.value : Domain 3 → E) =ᵐ[volume] (fun x => m x • u.value x) ∧
      (w.gradient : Domain 3 → Gradient 3 E) =ᵐ[volume]
        productGradient m u.value u.gradient := by
  refine exists_representative 𝕜 (u.weak.mul_cutoff hm.smooth.contDiffOn) ?_
    (hm.product_mem u).1
  refine (Lp.memLp u.value).mono
    (hm.smooth.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
    (.of_forall fun x => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm.bound x)

variable (𝕜 E) in
/-- Multiplication by an admissible function. -/
def Multiplier.toCLM : DotH1 𝕜 E →L[𝕜] DotH1 𝕜 E :=
  LinearMap.mkContinuous
    { toFun := fun u => (hm.exists_product u).choose
      map_add' := fun u v => ext_ae (by
        filter_upwards [(hm.exists_product (u + v)).choose_spec.1,
          (hm.exists_product u).choose_spec.1,(hm.exists_product v).choose_spec.1,
          Lp.coeFn_add (hm.exists_product u).choose.value (hm.exists_product v).choose.value,
          Lp.coeFn_add u.value v.value] with x h₁ h₂ h₃ h₄ h₅
        refine h₁.trans (?_ : m x • (u.value + v.value : L6 E) x =
          ((hm.exists_product u).choose.value + (hm.exists_product v).choose.value : L6 E) x)
        rw [h₅,h₄,Pi.add_apply,Pi.add_apply,h₂,h₃,smul_add])
      map_smul' := fun c u => ext_ae (by
        filter_upwards [(hm.exists_product (c • u)).choose_spec.1,
          (hm.exists_product u).choose_spec.1,
          Lp.coeFn_smul c (hm.exists_product u).choose.value,
          Lp.coeFn_smul c u.value] with x h₁ h₂ h₃ h₄
        refine h₁.trans (?_ : m x • (c • u.value : L6 E) x =
          (c • (hm.exists_product u).choose.value : L6 E) x)
        rw [h₄,h₃,Pi.smul_apply,Pi.smul_apply,h₂,smul_comm]) }
    (1 + 4 * (eLpNorm (fun x => arr (fderiv ℝ m x)) 3 volume).toReal) fun u => by
      change ‖(hm.exists_product u).choose‖ ≤ _
      rw [← DotH1.norm_gradient,Lp.norm_def,
        eLpNorm_congr_ae (hm.exists_product u).choose_spec.2]
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top hm.slope.ne ENNReal.ofReal_ne_top⟩) (hm.product_mem u).2
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hm.slope.ne
        ENNReal.ofReal_ne_top),ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),
        ENNReal.toReal_ofReal (norm_nonneg _)] at h
      refine h.trans ?_
      have h₂ := mul_le_mul_of_nonneg_left (value_le_four u)
        (ENNReal.toReal_nonneg (a := eLpNorm (fun x => arr (fderiv ℝ m x)) 3 volume))
      linarith

end Product

section Multiply

open Classical in
variable (𝕜 E) in
/-- Multiplication by m on the homogeneous space, zero if m is not admissible. -/
def multiply (m : Domain 3 → ℝ) : DotH1 𝕜 E →L[𝕜] DotH1 𝕜 E :=
  if hm : Multiplier m then hm.toCLM 𝕜 E else 0

variable {m : Domain 3 → ℝ} (hm : Multiplier m)
include hm

theorem multiply_spec (u : DotH1 𝕜 E) :
    ((multiply 𝕜 E m u).value : Domain 3 → E) =ᵐ[volume] (fun x => m x • u.value x) ∧
      ((multiply 𝕜 E m u).gradient : Domain 3 → Gradient 3 E) =ᵐ[volume]
        productGradient m u.value u.gradient := by
  rw [multiply,dif_pos hm]
  exact (hm.exists_product u).choose_spec

/-- The representative of the product. -/
theorem multiply_value (u : DotH1 𝕜 E) :
    ((multiply 𝕜 E m u).value : Domain 3 → E) =ᵐ[volume] fun x => m x • u.value x :=
  (multiply_spec hm u).1

theorem multiply_gradient (u : DotH1 𝕜 E) :
    ((multiply 𝕜 E m u).gradient : Domain 3 → Gradient 3 E) =ᵐ[volume]
      productGradient m u.value u.gradient := (multiply_spec hm u).2

/-- The operator norm on H is at most `1 + 4‖∂m‖₃`. -/
theorem multiply_norm : ‖multiply 𝕜 E m‖ ≤
    1 + 4 * (eLpNorm (fun x => arr (fderiv ℝ m x)) 3 volume).toReal := by
  rw [multiply,dif_pos hm]
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end Multiply

end Curvature.ProductSlab.Impulse
