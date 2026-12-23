import Curvature.ProductSlab.Cut
import Curvature.Restart.Completed.Spaces.Density
import Curvature.TransportCap.Squares

/-!
# The Sobolev inclusion of the gradient completion

Last part of condition (iii) in Definition `st:fd156-1:cut`. The completion of the compact smooth
functions for the gradient norm of a slice is realized by the classes `DotH1 𝕜 F` in `L⁶`, since
the metric of the slice is comparable to the Euclidean one. The scalar bound extends to values in a
finite dimensional inner product space by adding the squares of the components, and to classes by
continuity. This covers the real completion and the complex completion with its Hermitian norm.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology ENNReal RealInnerProductSpace
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form)
open Restart.Completed (Positive Elliptic leafVolume length cov arr pair_frame eLpNorm_leaf_le
  eLpNorm_length arr_cov)
open Sobolev.Homogeneous (Test DotH1 equivalence ι J_ι testValue_ae testGradient testGradient_ae
  ι_dense)
open Sobolev (S₃ S₃_pos)
open TransportCap (square_norm)

section Components

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : Measure Space} {G : Space → Form Space} {K : ℝ}

/-- The squared length is the sum of the squared lengths of the components. -/
theorem length_components {B : Form Space} (hB : Positive B) (U : Space →L[ℝ] F) :
    length B U ^ 2 = ∑ a, length B ((innerSL ℝ (stdOrthonormalBasis ℝ F a)).comp U) ^ 2 := by
  obtain ⟨b,hb⟩ := hB.exists_frame
  simp only [hB.length_sq,pair_frame hb,real_inner_self_eq_norm_sq,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    ((stdOrthonormalBasis ℝ F).sum_sq_norm_inner_right (U (b i))).symm

theorem sum_lintegral_le {ι X : Type*} [MeasurableSpace X] {ν : Measure X} (s : Finset ι)
    (f : ι → X → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ x, f i x ∂ν ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

theorem six_sq {X E : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup E]
    (f : X → E) : eLpNorm (fun x => ‖f x‖ ^ 2) 3 ν = eLpNorm f 6 ν ^ 2 := by
  have h := eLpNorm_norm_rpow (p := 3) (μ := ν) f (q := 2) (by norm_num)
  have he : (3:ℝ≥0∞) * ENNReal.ofReal 2 = 6 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  rw [he] at h
  simpa only [Real.rpow_ofNat,ENNReal.rpow_ofNat] using h

/-- The scalar bound gives the bound for values in an inner product space. -/
theorem vector_bound (hG : ∀ x, Positive (G x))
    (hs : ∀ f : Space → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → eLpNorm f 6 μ ≤
      ENNReal.ofReal K * eLpNorm (fun x => length (G x) (fderiv ℝ f x)) 2 μ)
    {f : Space → F} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    eLpNorm f 6 μ ≤ ENNReal.ofReal K * eLpNorm (fun x => length (G x) (fderiv ℝ f x)) 2 μ := by
  let b := stdOrthonormalBasis ℝ F
  let u a (x : Space) : ℝ := ⟪b a,f x⟫
  have hu a : ContDiff ℝ ∞ (u a) := contDiff_const.inner ℝ hf
  have hd a x : fderiv ℝ (u a) x = (innerSL ℝ (b a)).comp (fderiv ℝ f x) :=
    ((innerSL ℝ (b a)).hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv
  have h₁ : eLpNorm f 6 μ ^ 2 ≤ ∑ a, eLpNorm (u a) 6 μ ^ 2 := by
    rw [← six_sq]
    have he : (fun x => ‖f x‖ ^ 2) = ∑ a, fun x => ‖u a x‖ ^ 2 := by
      funext x
      rw [Finset.sum_apply]
      exact (b.sum_sq_norm_inner_right (f x)).symm
    rw [he]
    refine (eLpNorm_sum_le (fun a _ => ((hu a).continuous.norm.pow 2).aestronglyMeasurable)
      (by norm_num)).trans_eq ?_
    exact Finset.sum_congr rfl fun a _ => six_sq _
  have h₂ : ∑ a, eLpNorm (fun x => length (G x) (fderiv ℝ (u a) x)) 2 μ ^ 2 ≤
      eLpNorm (fun x => length (G x) (fderiv ℝ f x)) 2 μ ^ 2 := by
    simp only [square_norm]
    refine (sum_lintegral_le _ _).trans (lintegral_mono fun x => le_of_eq ?_)
    simp only [← ofReal_norm,Real.norm_of_nonneg (Real.sqrt_nonneg _),length,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine congrArg ENNReal.ofReal ((length_components (hG x) (fderiv ℝ f x)).trans ?_).symm
    exact Finset.sum_congr rfl fun a _ => by rw [hd]; rfl
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp ?_
  calc eLpNorm f 6 μ ^ 2 ≤ ∑ a, eLpNorm (u a) 6 μ ^ 2 := h₁
    _ ≤ ∑ a, (ENNReal.ofReal K * eLpNorm (fun x => length (G x) (fderiv ℝ (u a) x)) 2 μ) ^ 2 :=
      Finset.sum_le_sum fun a _ => pow_le_pow_left' (hs _ (hu a)
        (hc.comp_left (g := fun y => ⟪b a,y⟫) (inner_zero_right _))) 2
    _ ≤ _ := by
      simp only [mul_pow,← Finset.mul_sum]
      exact mul_le_mul_right h₂ _

end Components

section Classes

variable (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [FiniteDimensional ℝ F]
    {G : Space → Form Space} {lam K : ℝ}

/-- The class of a compact smooth function in the gradient completion. -/
def testElement (φ : Test F) : DotH1 𝕜 F := equivalence 𝕜 F (ι 𝕜 φ)

theorem testElement_value (φ : Test F) : ((testElement 𝕜 φ).value : Space → F) =ᵐ[volume] φ := by
  rw [testElement,DotH1.value_equivalence,J_ι]
  exact testValue_ae 𝕜 φ

theorem testElement_gradient (φ : Test F) : (testElement 𝕜 φ).gradient = testGradient 𝕜 φ :=
  congrArg Subtype.val ((equivalence 𝕜 F).symm_apply_apply (ι 𝕜 φ))

variable {𝕜}

/-- The `L⁶` norm of a class for the volume of a slice. -/
def valueSize (G : Space → Form Space) (u : DotH1 𝕜 F) : ℝ≥0∞ :=
  eLpNorm u.value 6 (leafVolume G)

/-- The gradient norm of a class for the metric of a slice. -/
def gradientSize (G : Space → Form Space) (u : DotH1 𝕜 F) : ℝ≥0∞ :=
  eLpNorm (fun x => length (G x) (cov (u.gradient x))) 2 (leafVolume G)

theorem value_sub (u v : DotH1 𝕜 F) : (u - v).value = u.value - v.value := rfl

theorem gradient_sub (u v : DotH1 𝕜 F) : (u - v).gradient = u.gradient - v.gradient :=
  congrArg Subtype.val (map_sub (Sobolev.Homogeneous.toCompletion 𝕜 F) u v)

variable (h : ∀ x, Elliptic (G x) lam)
include h

/-- The gradient norms of the slice and of the completion are equivalent. -/
theorem gradientSize_equiv (u : DotH1 𝕜 F) :
    gradientSize G u ≤ ENNReal.ofReal (lam ^ (5/4:ℝ)) * ‖u‖ₑ ∧
      ‖u‖ₑ ≤ ENNReal.ofReal (lam ^ (5/4:ℝ)) * gradientSize G u := by
  have hn : ‖u‖ₑ = eLpNorm (fun x => arr (cov (u.gradient x))) 2 volume := by
    simp only [arr_cov]
    rw [← ofReal_norm,← DotH1.norm_gradient,Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have he : (1/2:ℝ) + 3 / (2 * (2:ℝ≥0∞).toReal) = 5/4 := by norm_num
  have := eLpNorm_length h (p := 2) (by norm_num) fun x => cov (u.gradient x)
  rwa [he,← hn] at this

theorem valueSize_le (u : DotH1 𝕜 F) : valueSize G u ≤
    ENNReal.ofReal (lam ^ (3 / (2 * (6:ℝ≥0∞).toReal))) * (ENNReal.ofReal S₃ * ‖u‖ₑ) := by
  refine (eLpNorm_leaf_le h (by norm_num) _).trans (mul_le_mul_right ?_ _)
  have hn : eLpNorm u.value 6 volume = ENNReal.ofReal ‖u.value‖ := by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  rw [hn,← ofReal_norm,← ENNReal.ofReal_mul S₃_pos.le]
  exact ENNReal.ofReal_le_ofReal u.value_bound

/-- The `L⁶` norm of a slice is continuous on the completion. -/
theorem valueSize_continuous : Continuous (valueSize (𝕜 := 𝕜) (F := F) G) := by
  refine continuous_of_le_add_edist
    (ENNReal.ofReal (lam ^ (3 / (2 * (6:ℝ≥0∞).toReal))) * ENNReal.ofReal S₃)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) fun u v => ?_
  have hm (w : DotH1 𝕜 F) : AEStronglyMeasurable w.value (leafVolume G) :=
    (Lp.aestronglyMeasurable _).mono_ac Restart.Completed.leafVolume_ac
  have hs : ((u - v).value : Space → F) =ᵐ[leafVolume G] u.value - v.value :=
    Restart.Completed.leafVolume_ac.ae_le (Lp.coeFn_sub _ _)
  have he : (u.value : Space → F) =ᵐ[leafVolume G] v.value + (u - v).value := by
    filter_upwards [hs] with x hx
    rw [Pi.add_apply,hx,Pi.sub_apply,add_sub_cancel]
  calc valueSize G u = eLpNorm (v.value + (u - v).value : Space → F) 6 (leafVolume G) :=
        eLpNorm_congr_ae he
    _ ≤ valueSize G v + valueSize G (u - v) := eLpNorm_add_le (hm _) (hm _) (by norm_num)
    _ ≤ _ := by
      rw [edist_eq_enorm_sub,mul_assoc]
      exact add_le_add_right (valueSize_le h _) _

omit h [FiniteDimensional ℝ F] in
theorem length_measurable (hG : Chart.IsMetricOn G univ) {μ : Measure Space}
    {U : Space → Space →L[ℝ] F} (hU : AEStronglyMeasurable U μ) :
    AEStronglyMeasurable (fun x => length (G x) (U x)) μ := by
  refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
  exact (continuousOn_univ.mp
    (Restart.Completed.smooth_inv hG i j).continuousOn).aestronglyMeasurable.mul
      (((ContinuousLinearMap.apply ℝ F (Sobolev.axis i)).continuous.comp_aestronglyMeasurable
        hU).inner ((ContinuousLinearMap.apply ℝ F
          (Sobolev.axis j)).continuous.comp_aestronglyMeasurable hU))

/-- The gradient norm of a slice satisfies the triangle inequality. -/
theorem gradientSize_triangle (hG : Chart.IsMetricOn G univ) (u v : DotH1 𝕜 F) :
    gradientSize G u ≤ gradientSize G v + gradientSize G (u - v) := by
  have hm (w : DotH1 𝕜 F) : AEStronglyMeasurable (fun x => length (G x) (cov (w.gradient x)))
      (leafVolume G) := length_measurable hG (cov.continuous.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable _).mono_ac Restart.Completed.leafVolume_ac))
  have hs : ((u - v).gradient : Space → _) =ᵐ[leafVolume G] u.gradient - v.gradient := by
    rw [gradient_sub]
    exact Restart.Completed.leafVolume_ac.ae_le (Lp.coeFn_sub _ _)
  refine le_trans ?_ (eLpNorm_add_le (hm v) (hm (u - v)) (by norm_num))
  refine eLpNorm_mono_ae ?_
  filter_upwards [hs] with x hx
  have he : cov (u.gradient x) = cov (v.gradient x) + cov ((u - v).gradient x) := by
    rw [← map_add,hx,Pi.sub_apply,add_sub_cancel]
  rw [he,Real.norm_of_nonneg (show 0 ≤ length (G x) _ from Real.sqrt_nonneg _)]
  exact ((h x).positive.length_add_le _ _).trans (le_abs_self _)

/-- The gradient norm of a slice is continuous on the completion. -/
theorem gradientSize_continuous (hG : Chart.IsMetricOn G univ) :
    Continuous (gradientSize (𝕜 := 𝕜) (F := F) G) :=
  continuous_of_le_add_edist (ENNReal.ofReal (lam ^ (5/4:ℝ))) ENNReal.ofReal_ne_top fun u v =>
    (gradientSize_triangle h hG u v).trans (add_le_add_right (by
      rw [edist_eq_enorm_sub]
      exact (gradientSize_equiv h _).1) _)

omit h in
/-- On a compact smooth function the norms are the classical ones. -/
theorem testElement_sizes (φ : Test F) :
    valueSize G (testElement 𝕜 φ) = eLpNorm φ 6 (leafVolume G) ∧
      gradientSize G (testElement 𝕜 φ) =
        eLpNorm (fun x => length (G x) (fderiv ℝ φ x)) 2 (leafVolume G) := by
  constructor
  · exact eLpNorm_congr_ae (Restart.Completed.leafVolume_ac.ae_le (testElement_value 𝕜 φ))
  · refine eLpNorm_congr_ae (Restart.Completed.leafVolume_ac.ae_le ?_)
    rw [testElement_gradient]
    filter_upwards [testGradient_ae 𝕜 φ] with x hx
    rw [hx]
    exact congrArg (length (G x)) (Restart.Completed.cov_arr (fderiv ℝ φ x))

/-- The compact smooth bound extends to the completion. -/
theorem completion_inequality (hG : Chart.IsMetricOn G univ)
    (hs : ∀ φ : Test F, eLpNorm φ 6 (leafVolume G) ≤ ENNReal.ofReal K *
      eLpNorm (fun x => length (G x) (fderiv ℝ φ x)) 2 (leafVolume G)) (u : DotH1 𝕜 F) :
    valueSize G u ≤ ENNReal.ofReal K * gradientSize G u := by
  have hd : DenseRange (testElement 𝕜 (F := F)) :=
    (equivalence 𝕜 F).surjective.denseRange.comp (ι_dense 𝕜) (equivalence 𝕜 F).continuous
  refine hd.induction_on (p := fun u => valueSize G u ≤ ENNReal.ofReal K * gradientSize G u) u
    (isClosed_le (valueSize_continuous h)
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp (gradientSize_continuous h hG)))
    fun φ => ?_
  rw [(testElement_sizes φ).1,(testElement_sizes φ).2]
  exact hs φ

theorem gradientSize_tendsto {a : ℕ → DotH1 𝕜 F} :
    Tendsto (fun n => gradientSize G (a n)) atTop (𝓝 0) ↔ Tendsto a atTop (𝓝 0) := by
  have hz : Tendsto a atTop (𝓝 0) ↔ Tendsto (fun n => ‖a n‖ₑ) atTop (𝓝 0) :=
    tendsto_zero_iff_enorm_tendsto_zero
  have hc {s : ℕ → ℝ≥0∞} (h₀ : Tendsto s atTop (𝓝 0)) :
      Tendsto (fun n => ENNReal.ofReal (lam ^ (5/4:ℝ)) * s n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h₀ (.inr ENNReal.ofReal_ne_top)
  rw [hz]
  exact ⟨fun h₀ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc h₀)
      (fun _ => zero_le) fun n => (gradientSize_equiv h (a n)).2,
    fun h₀ => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc h₀)
      (fun _ => zero_le) fun n => (gradientSize_equiv h (a n)).1⟩

theorem valueSize_tendsto {a : ℕ → DotH1 𝕜 F} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => valueSize G (a n)) atTop (𝓝 0) := by
  have h₀ : valueSize G (0 : DotH1 𝕜 F) = 0 := le_antisymm ((valueSize_le h 0).trans_eq
    (by rw [enorm_zero,mul_zero,mul_zero])) zero_le
  rw [← h₀]
  exact ((valueSize_continuous h).tendsto 0).comp ha

/-- Each element of the completion is the `L⁶` limit of a gradient Cauchy sequence of compact
smooth functions. -/
theorem completion_limit (u : DotH1 𝕜 F) : ∃ φ : ℕ → Test F,
    Tendsto (fun n => gradientSize G (testElement 𝕜 (φ n) - u)) atTop (𝓝 0) ∧
      Tendsto (fun n => valueSize G (testElement 𝕜 (φ n) - u)) atTop (𝓝 0) := by
  have hd : DenseRange (testElement 𝕜 (F := F)) :=
    (equivalence 𝕜 F).surjective.denseRange.comp (ι_dense 𝕜) (equivalence 𝕜 F).continuous
  obtain ⟨a,ha,hu⟩ := mem_closure_iff_seq_limit.mp (hd u)
  choose φ hφ using ha
  have hz : Tendsto (fun n => testElement 𝕜 (φ n) - u) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr (hu.congr fun n => (hφ n).symm)
  exact ⟨φ,(gradientSize_tendsto h).mpr hz,valueSize_tendsto h hz⟩

/-- Each gradient Cauchy sequence of compact smooth functions represents exactly one element of
the completion, which is its `L⁶` limit. -/
theorem completion_cauchy (φ : ℕ → Test F)
    (hφ : Tendsto (fun p : ℕ × ℕ => gradientSize G (testElement 𝕜 (φ p.1) -
      testElement 𝕜 (φ p.2))) atTop (𝓝 0)) :
    ∃ u : DotH1 𝕜 F, Tendsto (fun n => gradientSize G (testElement 𝕜 (φ n) - u)) atTop (𝓝 0) ∧
      Tendsto (fun n => valueSize G (testElement 𝕜 (φ n) - u)) atTop (𝓝 0) ∧
      ∀ v : DotH1 𝕜 F, Tendsto (fun n => gradientSize G (testElement 𝕜 (φ n) - v)) atTop (𝓝 0) →
        v = u := by
  have hc : CauchySeq fun n => testElement 𝕜 (φ n) := by
    have hc : Tendsto (fun p : ℕ × ℕ => ENNReal.ofReal (lam ^ (5/4:ℝ)) * gradientSize G
        (testElement 𝕜 (φ p.1) - testElement 𝕜 (φ p.2))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hφ (.inr ENNReal.ofReal_ne_top)
    have he : Tendsto (fun p : ℕ × ℕ => edist (testElement 𝕜 (φ p.1)) (testElement 𝕜 (φ p.2)))
        atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
      (fun _ => zero_le) fun p => by
        dsimp only
        rw [edist_eq_enorm_sub]
        exact (gradientSize_equiv h _).2
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simp only [dist_edist]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  have hz : Tendsto (fun n => testElement 𝕜 (φ n) - u) atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.mpr hu
  refine ⟨u,(gradientSize_tendsto h).mpr hz,valueSize_tendsto h hz,fun v hv => ?_⟩
  exact tendsto_nhds_unique (tendsto_sub_nhds_zero_iff.mp ((gradientSize_tendsto h).mp hv)) hu

end Classes

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S) {lam K : ℝ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem Cut.elliptic (hc : D.Cut W lam K) (r : W.J) (x : Space) : Elliptic (D.form W r x) lam :=
  ⟨(D.form_positive W r x).symm,hc.one_le_lam,fun v => (hc.metric r x v).1,
    fun v => (hc.metric r x v).2⟩

/-- Condition (iii) for compact smooth functions with values in a finite dimensional inner product
space, in particular for complex functions with their Hermitian gradient length. -/
theorem Sobolev.vector (hs : D.Sobolev W K) (r : W.J) {f : Space → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : eLpNorm f 6 (D.μ (D.time W r)) ≤ ENNReal.ofReal K *
      eLpNorm (fun x => length (D.form W r x) (fderiv ℝ f x)) 2 (D.μ (D.time W r)) :=
  vector_bound (D.form_positive W r) (hs.scalar r) hf hc

/-- Condition (iii) on the gradient completion of a slice, real or complex. -/
theorem Sobolev.completion {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hc : D.Cut W lam K) (hs : D.Sobolev W K) (r : W.J) (u : DotH1 𝕜 F) :
    valueSize (D.form W r) u ≤ ENNReal.ofReal K * gradientSize (D.form W r) u := by
  refine completion_inequality (hc.elliptic D W r) (D.form_metric W r) (fun φ => ?_) u
  rw [D.volume_form W r]
  exact hs.vector D W r φ.contDiff φ.hasCompactSupport

end Framed
end Curvature.ProductSlab
