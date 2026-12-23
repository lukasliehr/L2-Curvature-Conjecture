import Curvature.Optical.FixedFace.Cap.Bundle
import Curvature.Optical.FixedFace.Sources
import Curvature.Optical.ShortNull.Half.Flat
import Curvature.Sharp.Sobolev.FirstOrder
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Half-order multipliers from scalar functions to a cap bundle

For `st:fd109-1:energy-initial`. A smooth section M with bounded length and with ∇M in L⁴ maps a
scalar function g to the section gM. The product rule, Hölder with exponents four and the planar
embedding of H¹ in L⁴ give the first order bound on compact smooth functions. The map extends to
H¹ with values in the closed graph, and quadratic interpolation with the L² bound gives the
half-order bound by the Fourier norm of g.
-/

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace SchwartzMap
noncomputable section

namespace Curvature.Optical.FixedFace.CapBundle

open Heat.Plane (Comparable X)
open Interpolation (inclusion Pair)
open Sharp.Interpolation (complexPair complex_total complex_size)
open ShortNull (flatHalf)
open Sobolev (Hs L2Class axis)

variable {K : ℝ} {ι : Type*} [Fintype ι] (B : CapBundle K ι)

local notation "W" => EuclideanSpace ℝ ι
local notation "W₂" => PiLp 2 fun _ : Fin 2 => EuclideanSpace ℝ ι
local notation "μ" => B.plane.μ

/-! ## The product rule -/

theorem gradient_mul {r : X → ℝ} {M : X → W} {x : X} (hr : DifferentiableAt ℝ r x)
    (hM : DifferentiableAt ℝ M x) :
    B.gradient (fun y => r y • M y) x =
      WithLp.toLp 2 (fun a => fderiv ℝ r x (B.axes a x) • M x) + r x • B.gradient M x := by
  refine PiLp.ext fun a => ?_
  rw [PiLp.add_apply,PiLp.smul_apply]
  simp only [gradient_apply,fderiv_fun_smul hr hM,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,map_smul,smul_add]
  abel

/-- The length of a covector in the orthonormal frame. -/
theorem covector_length (L : X →L[ℝ] ℝ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ w, |L w| ≤ b * ‖w‖) (x : X) :
    √(∑ a, L (B.axes a x) ^ 2) ≤ √K * b := by
  set N := √(∑ a, L (B.axes a x) ^ 2)
  have hK : 0 < K := B.plane.pos
  have hN : N ^ 2 = ∑ a, L (B.axes a x) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
  let w := ∑ a, L (B.axes a x) • B.axes a x
  have hw : L w = N ^ 2 := by
    simp only [w,map_sum,map_smul,smul_eq_mul,hN,sq]
  have hg : B.plane.g x w w = N ^ 2 := by
    simp only [w,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,B.ortho,hN,sq,mul_ite,mul_one,
      mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hl : ‖w‖ ≤ √K * N := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have hh := (B.plane.bounds x w).1
    rw [hg,inv_mul_le_iff₀ hK] at hh
    rwa [mul_pow,Real.sq_sqrt hK.le]
  have hz : N ^ 2 ≤ b * (√K * N) := by
    rw [← hw]
    exact (le_abs_self _).trans ((h w).trans (mul_le_mul_of_nonneg_left hl hb))
  rcases (Real.sqrt_nonneg _ : 0 ≤ N).eq_or_lt with h₀ | h₀
  · rw [show N = 0 from h₀.symm]
    positivity
  · refine le_of_mul_le_mul_right ?_ h₀
    nlinarith only [hz]

private theorem pair_length (c : Fin 2 → ℝ) (u : W) :
    ‖(WithLp.toLp 2 (fun a => c a • u) : W₂)‖ = √(∑ a, c a ^ 2) * ‖u‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [← Finset.sum_mul,Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-! ## Complex test functions -/

section Test

variable (φ : 𝓢(X,ℂ))

private theorem slope_norm (j : Fin 2) :
    eLpNorm (fun x => fderiv ℝ φ x (axis j)) 2 volume ≤ ‖Hs.ofSchwartz 1 φ‖ₑ := by
  obtain ⟨g,hg⟩ := Hs.exists_gradient (Hs.ofSchwartz 1 φ)
  have hu := Hs.norm_one_sq hg
  have hv : ⇑(Hs.physical zero_le_one (Hs.ofSchwartz 1 φ) : L2Class 2 ℂ) =ᵐ[volume] φ := by
    rw [Hs.physical_ofSchwartz]
    exact φ.coeFn_toLp 2
  have hd : ContDiffOn ℝ 1 φ (⊤ : TopologicalSpace.Opens X) := (φ.smooth 1).contDiffOn
  have he := ((hg.2 j).congr (ae_restrict_of_ae hv) EventuallyEq.rfl).unique
    (Sobolev.hasWeakDeriv_of_contDiffOn hd (axis j))
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at he
  rw [← eLpNorm_congr_ae he]
  refine (eLpNorm_mono fun x => PiLp.norm_apply_le (g x) j).trans ?_
  rw [← Lp.enorm_def]
  refine enorm_le_iff_norm_le.mpr (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
  rw [hu]
  exact le_add_of_nonneg_left (sq_nonneg _)

private theorem value_norm : eLpNorm φ 2 volume ≤ ‖Hs.ofSchwartz 1 φ‖ₑ := by
  have hv : ⇑(Hs.physical zero_le_one (Hs.ofSchwartz 1 φ) : L2Class 2 ℂ) =ᵐ[volume] φ := by
    rw [Hs.physical_ofSchwartz]
    exact φ.coeFn_toLp 2
  rw [← eLpNorm_congr_ae hv,← Lp.enorm_def]
  exact enorm_le_iff_norm_le.mpr (Hs.physical_norm_le _ _)

private theorem four_norm : eLpNorm φ 4 volume ≤ 8 * ‖Hs.ofSchwartz 1 φ‖ₑ := by
  have hv : ⇑(Hs.physical zero_le_one (Hs.ofSchwartz 1 φ) : L2Class 2 ℂ) =ᵐ[volume] φ := by
    rw [Hs.physical_ofSchwartz]
    exact φ.coeFn_toLp 2
  have h := Sharp.PlaneSobolev.order_one (r := 4) (by norm_num) (Hs.ofSchwartz 1 φ)
  rw [eLpNorm_congr_ae hv,show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2 ^ 2 by norm_num]; simp,
    ENNReal.ofReal_ofNat] at h
  refine h.trans_eq ?_
  congr 1
  norm_num

private theorem real_deriv (x w : X) :
    fderiv ℝ (fun y => (φ y).re) x w = (fderiv ℝ φ x w).re :=
  DFunLike.congr_fun ((Complex.reCLM.hasFDerivAt.comp x
    (φ.differentiable.differentiableAt (x := x)).hasFDerivAt).fderiv) w

private theorem real_deriv_le (x w : X) :
    |fderiv ℝ (fun y => (φ y).re) x w| ≤ (∑ j, ‖fderiv ℝ φ x (axis j)‖) * ‖w‖ := by
  rw [real_deriv]
  refine (Complex.abs_re_le_norm _).trans ?_
  conv_lhs => rw [← Sobolev.sum_coord_axis w,map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) (norm_nonneg _)

end Test

/-! ## The map on compact test functions -/

/-- The compact test functions. -/
private def tests : Submodule ℝ 𝓢(X,ℂ) where
  carrier := {φ | HasCompactSupport φ}
  zero_mem' := HasCompactSupport.zero
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul_left (f := fun _ => c)

private def source : tests →ₗ[ℝ] Hs 1 2 ℂ :=
  (((Hs.ofSchwartz 1 : 𝓢(X,ℂ) →L[ℂ] Hs 1 2 ℂ).restrictScalars ℝ).toLinearMap).comp tests.subtype

private theorem source_dense : DenseRange source := by
  have h := Sobolev.Hs.dense_compact_physical (F := ℂ) 1 2
  refine h.mono ?_
  rintro _ ⟨φ,hφ,rfl⟩
  exact ⟨⟨φ,hφ⟩,rfl⟩

private theorem area_norm {F : Type*} [NormedAddCommGroup F] (f : X → F) {p : ℝ≥0∞}
    (hp : 1 ≤ p.toReal) : eLpNorm f p μ ≤ ENNReal.ofReal K * eLpNorm f p volume := by
  refine (ShortNull.eLpNorm_area B.plane f p).1.trans (mul_le_mul_left ?_ _)
  refine ENNReal.ofReal_le_ofReal ?_
  calc K ^ p.toReal⁻¹ ≤ K ^ (1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le B.plane.one_le (inv_le_one_of_one_le₀ hp)
    _ = K := Real.rpow_one K

section Lift

variable {M : X → EuclideanSpace ℝ ι} (hM : ContDiff ℝ ∞ M) {a m : ℝ}

private def prod (M : X → W) (φ : 𝓢(X,ℂ)) (x : X) : W := (φ x).re • M x

private theorem real_smooth (φ : 𝓢(X,ℂ)) : ContDiff ℝ ∞ fun x => (φ x).re :=
  Complex.reCLM.contDiff.comp (φ.smooth ⊤)

include hM in
private theorem prod_smooth (φ : 𝓢(X,ℂ)) : ContDiff ℝ ∞ (prod M φ) := (real_smooth φ).smul hM

omit [Fintype ι] in
private theorem prod_compact {φ : 𝓢(X,ℂ)} (hφ : HasCompactSupport φ) :
    HasCompactSupport (prod M φ) :=
  HasCompactSupport.intro hφ fun x hx => by
    rw [prod,image_eq_zero_of_notMem_tsupport hx,Complex.zero_re,zero_smul]

include hM in
private theorem prod_memLp (φ : tests) :
    MemLp (prod M φ.val) 2 μ ∧ MemLp (B.gradient (prod M φ.val)) 2 μ :=
  ⟨(prod_smooth hM φ.val).continuous.memLp_of_hasCompactSupport (prod_compact φ.property),
    (B.gradient_smooth (prod_smooth hM φ.val)).continuous.memLp_of_hasCompactSupport
      (B.gradient_compact (prod_compact φ.property))⟩

omit [Fintype ι] in
private theorem prod_add (φ ψ : 𝓢(X,ℂ)) : prod M (φ + ψ) = prod M φ + prod M ψ := by
  funext x
  simp only [prod,add_apply,Complex.add_re,add_smul,Pi.add_apply]

omit [Fintype ι] in
private theorem prod_smul (c : ℝ) (φ : 𝓢(X,ℂ)) : prod M (c • φ) = c • prod M φ := by
  funext x
  simp only [prod,smul_apply,Complex.smul_re,smul_eq_mul,mul_smul,Pi.smul_apply]

/-- The pair of the product and its derivative. -/
private def lift : tests →ₗ[ℝ] WithLp 2 (B.Sections × B.Slopes) where
  toFun φ := WithLp.toLp 2 ((B.prod_memLp hM φ).1.toLp _,(B.prod_memLp hM φ).2.toLp _)
  map_add' φ ψ := by
    have h₁ : prod M (φ + ψ).val = prod M φ.val + prod M ψ.val := prod_add _ _
    have h₂ : B.gradient (prod M (φ + ψ).val) =
        B.gradient (prod M φ.val) + B.gradient (prod M ψ.val) := by
      funext x
      rw [h₁]
      exact B.gradient_add ((prod_smooth hM φ.val).differentiable (by simp) x)
        ((prod_smooth hM ψ.val).differentiable (by simp) x)
    have hφ := B.prod_memLp hM φ
    have hψ := B.prod_memLp hM ψ
    have hs := B.prod_memLp hM (φ + ψ)
    exact congrArg (WithLp.toLp 2) (Prod.ext
      ((MemLp.toLp_congr hs.1 (hφ.1.add hψ.1) (.of_eq h₁)).trans (MemLp.toLp_add hφ.1 hψ.1))
      ((MemLp.toLp_congr hs.2 (hφ.2.add hψ.2) (.of_eq h₂)).trans (MemLp.toLp_add hφ.2 hψ.2)))
  map_smul' c φ := by
    have h₁ : prod M (c • φ).val = c • prod M φ.val := prod_smul _ _
    have h₂ : B.gradient (prod M (c • φ).val) = c • B.gradient (prod M φ.val) := by
      funext x
      rw [h₁]
      exact B.gradient_smul ((prod_smooth hM φ.val).differentiable (by simp) x) c
    have hφ := B.prod_memLp hM φ
    have hs := B.prod_memLp hM (c • φ)
    exact congrArg (WithLp.toLp 2) (Prod.ext
      ((MemLp.toLp_congr hs.1 (hφ.1.const_smul c) (.of_eq h₁)).trans
        (MemLp.toLp_const_smul c hφ.1))
      ((MemLp.toLp_congr hs.2 (hφ.2.const_smul c) (.of_eq h₂)).trans
        (MemLp.toLp_const_smul c hφ.2)))

private theorem lift_core (φ : tests) :
    (B.lift hM φ).ofLp ∈ (B.core : Set (B.Sections × B.Slopes)) :=
  ⟨prod M φ.val,prod_smooth hM φ.val,prod_compact φ.property,(B.prod_memLp hM φ).1.coeFn_toLp,
    (B.prod_memLp hM φ).2.coeFn_toLp⟩

variable (ha : ∀ x, ‖M x‖ ≤ a) (hm : 0 ≤ m)
  (hg : eLpNorm (B.gradient M) 4 B.plane.μ ≤ ENNReal.ofReal m)

include ha in
private theorem bound_nonneg : 0 ≤ a := (norm_nonneg _).trans (ha 0)

include ha in
private theorem value_bound {f : X → ℂ} :
    eLpNorm (fun x => (f x).re • M x) 2 μ ≤ ENNReal.ofReal (a * K) * eLpNorm f 2 volume := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f) (c := a) (.of_forall fun x => ?_) 2).trans ?_
  · rw [norm_smul,mul_comm]
    exact mul_le_mul (ha x) (Complex.abs_re_le_norm _) (norm_nonneg _) (bound_nonneg ha)
  · rw [ENNReal.ofReal_mul (bound_nonneg ha),mul_assoc]
    exact mul_le_mul_right (B.area_norm f (by simp)) _

include hM ha hm hg in
private theorem slope_bound (φ : 𝓢(X,ℂ)) :
    eLpNorm (B.gradient (prod M φ)) 2 μ ≤
      ENNReal.ofReal (K ^ 2 * (2 * a + 8 * m)) * ‖Hs.ofSchwartz 1 φ‖ₑ := by
  have hK := B.plane.one_le
  have hK₀ := B.plane.pos
  have ha₀ := bound_nonneg ha
  let r (x : X) : ℝ := (φ x).re
  have hr : ContDiff ℝ ∞ r := real_smooth φ
  let f₁ (x : X) : W₂ := WithLp.toLp 2 fun i => fderiv ℝ r x (B.axes i x) • M x
  let f₂ (x : X) : W₂ := r x • B.gradient M x
  have he : B.gradient (prod M φ) = f₁ + f₂ := funext fun x =>
    B.gradient_mul (hr.differentiable (by simp) x) (hM.differentiable (by simp) x)
  have hc₁ : Continuous f₁ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    ((hr.continuous_fderiv (by simp)).clm_apply (B.smooth_axes i).continuous).smul hM.continuous)
  have hc₂ : Continuous f₂ := hr.continuous.smul (B.gradient_smooth hM).continuous
  have h₁ : eLpNorm f₁ 2 μ ≤ ENNReal.ofReal (K ^ 2 * (2 * a)) * ‖Hs.ofSchwartz 1 φ‖ₑ := by
    let s (j : Fin 2) (x : X) : ℝ := ‖fderiv ℝ φ x (axis j)‖
    have hs (j) : Continuous (s j) :=
      ((φ.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const |>.norm
    have hp (x : X) : ‖f₁ x‖ ≤ (√K * a) * ‖(∑ j, s j) x‖ := by
      have hn : 0 ≤ ∑ j, ‖fderiv ℝ φ x (axis j)‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
      rw [pair_length,Finset.sum_apply,Real.norm_of_nonneg hn]
      refine (mul_le_mul (B.covector_length _ hn (real_deriv_le φ x) x) (ha x) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall hp) 2).trans ?_
    have hsum : eLpNorm (∑ j, s j) 2 μ ≤ ENNReal.ofReal (2 * K) * ‖Hs.ofSchwartz 1 φ‖ₑ := by
      refine (eLpNorm_sum_le (fun j _ => (hs j).aestronglyMeasurable) (by norm_num)).trans ?_
      have hj (j : Fin 2) : eLpNorm (s j) 2 μ ≤ ENNReal.ofReal K * ‖Hs.ofSchwartz 1 φ‖ₑ := by
        refine (B.area_norm (s j) (by simp)).trans (mul_le_mul_right ?_ _)
        rw [eLpNorm_norm]
        exact slope_norm φ j
      refine (Finset.sum_le_sum fun j _ => hj j).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ENNReal.ofReal_mul zero_le_two,mul_assoc]
      norm_num
    refine (mul_le_mul_right hsum _).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hq : √K ≤ K := Real.sqrt_le_self_iff.mpr (Or.inr hK)
    calc √K * a * (2 * K) = √K * (2 * a * K) := by ring
      _ ≤ K * (2 * a * K) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = K ^ 2 * (2 * a) := by ring
  have h₂ : eLpNorm f₂ 2 μ ≤ ENNReal.ofReal (K ^ 2 * (8 * m)) * ‖Hs.ofSchwartz 1 φ‖ₑ := by
    haveI : ENNReal.HolderTriple 4 4 2 := ⟨by
      have h : ((4:ℝ≥0∞))⁻¹ = 2⁻¹ * 2⁻¹ := by
        rw [← ENNReal.mul_inv (by simp) (by simp)]
        norm_num
      rw [h,← mul_add,ENNReal.inv_two_add_inv_two,mul_one]⟩
    have hr₄ : eLpNorm r 4 μ ≤ ENNReal.ofReal (K * 8) * ‖Hs.ofSchwartz 1 φ‖ₑ := by
      refine (B.area_norm r (by norm_num)).trans ?_
      rw [ENNReal.ofReal_mul hK₀.le,mul_assoc,ENNReal.ofReal_ofNat]
      refine mul_le_mul_right ((eLpNorm_mono fun x => ?_).trans (four_norm φ)) _
      exact Complex.abs_re_le_norm _
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2)
      (B.gradient_smooth hM).continuous.aestronglyMeasurable
      hr.continuous.aestronglyMeasurable).trans ?_
    refine (mul_le_mul' hr₄ hg).trans ?_
    rw [mul_right_comm,← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    nlinarith only [mul_nonneg (mul_nonneg hK₀.le hm) (sub_nonneg.mpr hK)]
  rw [he]
  refine (eLpNorm_add_le hc₁.aestronglyMeasurable hc₂.aestronglyMeasurable (by norm_num)).trans ?_
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),← mul_add]

include ha hm hg in
private theorem lift_bound (φ : tests) :
    ‖B.lift hM φ‖ ≤ K ^ 2 * (1 + 3 * a + 8 * m) * ‖source φ‖ := by
  have hK := B.plane.one_le
  have hK₀ := B.plane.pos
  have ha₀ := bound_nonneg ha
  obtain ⟨hn,-,hs,-⟩ := B.graph_norms (B.lift hM φ).ofLp
  refine (hn.trans_le hs).trans ?_
  have h₁ : ‖(B.lift hM φ).ofLp.1‖ ≤ a * K * ‖source φ‖ := by
    refine (Lp.norm_toLp _ (B.prod_memLp hM φ).1).trans_le ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_mul (by positivity),ofReal_norm]
    exact (B.value_bound ha).trans (mul_le_mul_right (value_norm φ.val) _)
  have h₂ : ‖(B.lift hM φ).ofLp.2‖ ≤ K ^ 2 * (2 * a + 8 * m) * ‖source φ‖ := by
    refine (Lp.norm_toLp _ (B.prod_memLp hM φ).2).trans_le ?_
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [ENNReal.ofReal_mul (by positivity),ofReal_norm]
    exact B.slope_bound hM ha hm hg φ.val
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  nlinarith only [mul_nonneg (mul_nonneg hK₀.le ha₀) (sub_nonneg.mpr hK),sq_nonneg K]

/-! ## The map on the first order space -/

/-- The extension of the product to H¹. -/
private def multiply : Hs 1 2 ℂ →L[ℝ] WithLp 2 (B.Sections × B.Slopes) :=
  (B.lift hM).extendOfNorm source

include ha hm hg in
private theorem multiply_source (φ : tests) : B.multiply hM (source φ) = B.lift hM φ :=
  LinearMap.extendOfNorm_eq source_dense ⟨_,B.lift_bound hM ha hm hg⟩ φ

include ha hm hg in
private theorem multiply_bound (v : Hs 1 2 ℂ) :
    ‖B.multiply hM v‖ ≤ K ^ 2 * (1 + 3 * a + 8 * m) * ‖v‖ :=
  LinearMap.norm_extendOfNorm_apply_le source_dense _ (B.lift_bound hM ha hm hg) v

include ha hm hg in
private theorem multiply_mem (v : Hs 1 2 ℂ) : B.multiply hM v ∈ B.graph 2 := by
  refine source_dense.induction_on (p := fun v => B.multiply hM v ∈ B.graph 2) v ?_ fun φ => ?_
  · exact (Submodule.isClosed_topologicalClosure _).preimage (B.multiply hM).continuous
  · rw [B.multiply_source hM ha hm hg,mem_graph]
    exact subset_closure (B.lift_core hM φ)

include hM ha in
private theorem scale_memLp (u : L2Class 2 ℂ) : MemLp (fun x => (u x).re • M x) 2 μ := by
  refine ⟨((Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).smul
    hM.continuous.aestronglyMeasurable).mono_ac (withDensity_absolutelyContinuous _ _),?_⟩
  exact (B.value_bound ha).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp u).2)

/-- The product on the classes of order zero. -/
private def scale : L2Class 2 ℂ →L[ℝ] B.Sections :=
  LinearMap.mkContinuous
    { toFun := fun u => (B.scale_memLp hM ha u).toLp _
      map_add' := fun u w => by
        have hu := B.scale_memLp hM ha u
        have hw := B.scale_memLp hM ha w
        refine (MemLp.toLp_congr (B.scale_memLp hM ha (u + w)) (hu.add hw) ?_).trans
          (MemLp.toLp_add hu hw)
        refine B.plane.ae_iff.mpr ((Lp.coeFn_add u w).mono fun x hx => ?_)
        dsimp only [Pi.add_apply]
        rw [hx,Pi.add_apply,Complex.add_re,add_smul]
      map_smul' := fun c u => by
        have hu := B.scale_memLp hM ha u
        refine (MemLp.toLp_congr (B.scale_memLp hM ha (c • u)) (hu.const_smul c) ?_).trans
          (MemLp.toLp_const_smul c hu)
        refine B.plane.ae_iff.mpr ((Lp.coeFn_smul c u).mono fun x hx => ?_)
        dsimp only [Pi.smul_apply]
        rw [hx,Pi.smul_apply,Complex.smul_re,smul_eq_mul,mul_smul] }
    (a * K) fun u => by
      have ha₀ := bound_nonneg ha
      have hK₀ := B.plane.pos
      refine (Lp.norm_toLp _ (B.scale_memLp hM ha u)).trans_le ?_
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_mul (by positivity),ofReal_norm,Lp.enorm_def]
      exact B.value_bound ha

private theorem scale_bound (u : L2Class 2 ℂ) : ‖B.scale hM ha u‖ ≤ a * K * ‖u‖ :=
  ((B.scale hM ha).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (mul_nonneg (bound_nonneg ha) B.plane.pos.le) _)
    (norm_nonneg _))

include hm hg in
private theorem multiply_first (v : Hs 1 2 ℂ) :
    (B.multiply hM v).ofLp.1 = B.scale hM ha (Hs.physical zero_le_one v) := by
  have he : (fun v => (B.multiply hM v).ofLp.1) =
      fun v => B.scale hM ha (Hs.physical zero_le_one v) := by
    refine source_dense.equalizer
      ((WithLp.prod_continuous_ofLp 2 _ _).fst.comp (B.multiply hM).continuous)
      ((B.scale hM ha).continuous.comp (Hs.physical zero_le_one).continuous) ?_
    funext φ
    change (B.multiply hM (source φ)).ofLp.1 = B.scale hM ha (Hs.physical zero_le_one (source φ))
    rw [B.multiply_source hM ha hm hg]
    refine MemLp.toLp_congr (B.prod_memLp hM φ).1 (B.scale_memLp hM ha _) ?_
    have hv : ⇑(Hs.physical zero_le_one (source φ) : L2Class 2 ℂ) =ᵐ[volume] φ.val := by
      change ⇑(Hs.physical zero_le_one (Hs.ofSchwartz 1 φ.val) : L2Class 2 ℂ) =ᵐ[volume] _
      rw [Hs.physical_ofSchwartz]
      exact φ.val.coeFn_toLp 2
    refine B.plane.ae_iff.mpr (hv.mono fun x hx => ?_)
    dsimp only [prod]
    rw [hx]
  exact congrFun he v

end Lift

/-! ## Interpolation -/

/-- The complex pair as a pair over the reals. -/
private def scalarPair : Pair ℝ (L2Class 2 ℂ) (L2Class 2 ℂ) (Hs 1 2 ℂ) :=
  inclusion ((Hs.physical zero_le_one : Hs 1 2 ℂ →L[ℂ] L2Class 2 ℂ).toLinearMap.restrictScalars ℝ)
    (Hs.physical_injective zero_le_one)

private theorem scalar_size (u : L2Class 2 ℂ) :
    scalarPair.size (1/2) u = (complexPair ℂ).size (1/2) u := rfl

/-- A smooth section M with length at most a and `‖∇M‖_{L⁴} ≤ m` multiplies scalar functions of
order one half to sections of order one half. -/
theorem half_mul {M : X → W} (hM : ContDiff ℝ ∞ M) {a m : ℝ} (ha : ∀ x, ‖M x‖ ≤ a) (hm : 0 ≤ m)
    (hg : eLpNorm (B.gradient M) 4 μ ≤ ENNReal.ofReal m) (g : X → ℝ) :
    B.half 2 (fun x => g x • M x) ≤
      ENNReal.ofReal (K ^ 2 * (1 + 3 * a + 8 * m) * √(Curvature.Interpolation.c (1/2))) *
        flatHalf g := by
  have hK := B.plane.one_le
  have hK₀ := B.plane.pos
  have ha₀ := bound_nonneg ha
  have hs : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
  have hc : 0 < √(Curvature.Interpolation.c (1/2)) :=
    Real.sqrt_pos.mpr (Curvature.Interpolation.c_pos hs)
  have hb : 0 < K ^ 2 * (1 + 3 * a + 8 * m) := by positivity
  by_cases h : MemLp g 2 volume
  swap
  · rw [ShortNull.flatHalf_top h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hb hc)).ne']
    exact le_top
  have h' : MemLp (ShortNull.complexify g) 2 volume :=
    ShortNull.memLp_complexify.mpr h
  let u : L2Class 2 ℂ := h'.toLp _
  have hT : Pair.Transfers scalarPair (B.pair 2) (K ^ 2 * (1 + 3 * a + 8 * m))
      (K ^ 2 * (1 + 3 * a + 8 * m)) u (B.scale hM ha u) := by
    intro w v he
    refine ⟨B.scale hM ha w,⟨B.multiply hM v,B.multiply_mem hM ha hm hg v⟩,?_,?_,
      B.multiply_bound hM ha hm hg v⟩
    · change B.scale hM ha w + (B.multiply hM v).ofLp.1 = B.scale hM ha u
      rw [B.multiply_first hM ha hm hg,← map_add]
      exact congrArg _ he
    · refine (B.scale_bound hM ha w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      nlinarith only [mul_nonneg (mul_nonneg hK₀.le ha₀) (sub_nonneg.mpr hK),
        mul_nonneg (sq_nonneg K) hm,mul_nonneg (sq_nonneg K) ha₀,sq_nonneg K]
  have H := hT.size_max (Pair.mem_inclusion _ _) hb.le (1/2)
  rw [max_self,scalar_size,complex_size hs,← mul_assoc,← ENNReal.ofReal_mul hb.le] at H
  have hu : ⇑u =ᵐ[μ] ShortNull.complexify g := B.plane.ae_iff.mpr h'.coeFn_toLp
  have he : (fun x => g x • M x) =ᵐ[μ] fun x => (u x).re • M x := hu.mono fun x hx => by
    dsimp only
    rw [hx,ShortNull.complexify_real,Complex.ofReal_re]
  rw [B.half_congr he,B.half_of_memLp (B.scale_memLp hM ha u),ShortNull.flatHalf_of_memLp h']
  exact H

end Curvature.Optical.FixedFace.CapBundle
