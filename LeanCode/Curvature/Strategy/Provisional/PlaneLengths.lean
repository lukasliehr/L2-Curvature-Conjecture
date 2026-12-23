import Curvature.Optical.InitialCap.Expansion.Covariant
import Curvature.Sharp.Frame.Density.Leaf

/-!
# Coordinate components and tensor lengths on a plane

For Lemma `st:fd152-2:cap-metric`. On a plane with a metric comparable to the Euclidean one the
coordinate components of covectors and bilinear forms are bounded by their lengths in the metric.
If a function has the differential `β g(Y,·)`, then its second derivative consists of the
derivative of `β`, the intrinsic derivative of `Y` and the first derivatives of the metric.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Heat.Plane (Comparable Mat)
open Optical
open Optical.Bootstrap (Root.frame Root.leaf)
open Optical.InitialCap (connectionForm connectionForm_apply formL form_matrix)
open Sobolev (Domain axis classicalGradient)

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 3

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Gradients in the standard basis -/

section Gradient
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Domain d → E)
  (x : Domain d)

theorem fderiv_le_gradient : ‖fderiv ℝ f x‖ ≤ ‖classicalGradient f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv : fderiv ℝ f x v = ∑ j, v j • fderiv ℝ f x (axis j) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul]
  rw [hv,PiLp.norm_eq_of_L2,EuclideanSpace.norm_eq,mul_comm]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem gradient_le_fderiv : ‖classicalGradient f x‖ ≤ √d * ‖fderiv ℝ f x‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  refine (Finset.sum_le_card_nsmul _ _ (‖fderiv ℝ f x‖^2) fun j _ => ?_).trans_eq (by simp)
  have h : ‖(axis j : Domain d)‖ = 1 := by simp [axis]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((fderiv ℝ f x).le_opNorm _).trans_eq (by rw [h,mul_one])) 2

end Gradient

/-- The matrix of a bilinear form on the plane. -/
def planeMatrix : Chart.Form R₂ →L[ℝ] Mat := LinearMap.toContinuousLinearMap {
  toFun F := Matrix.of fun i j => F (axis i) (axis j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The first derivatives of a metric and of its matrix are comparable by an absolute constant. -/
theorem metric_gradient : ∃ A : ℝ, 1 ≤ A ∧ ∀ {K : ℝ} (P : Comparable K) (y : R₂),
    ‖fderiv ℝ P.g y‖ ≤ A * ‖classicalGradient P.matrix y‖ ∧
      ‖classicalGradient P.matrix y‖ ≤ A * ‖fderiv ℝ P.g y‖ := by
  refine ⟨max 1 (max ‖formL‖ (√(2:ℕ) * ‖planeMatrix‖)),le_max_left _ _,fun {K} P y => ⟨?_,?_⟩⟩
  · have hm : DifferentiableAt ℝ P.matrix y :=
      (InitialCap.matrix_smooth P).differentiable (by simp) y
    have he : P.g = fun y => formL (P.matrix y) := funext fun y => (form_matrix P y).symm
    have h : fderiv ℝ P.g y = formL.comp (fderiv ℝ P.matrix y) := by
      conv_lhs => rw [he]
      exact (formL.hasFDerivAt.comp y hm.hasFDerivAt).fderiv
    rw [h]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (fderiv_le_gradient _ _)
      (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))
  · have hg : DifferentiableAt ℝ P.g y := P.smooth.differentiable (by simp) y
    have h : fderiv ℝ P.matrix y = planeMatrix.comp (fderiv ℝ P.g y) :=
      (planeMatrix.hasFDerivAt.comp y hg.hasFDerivAt).fderiv
    refine (gradient_le_fderiv P.matrix y).trans ?_
    rw [h]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (Real.sqrt_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

/-! ### Components and lengths -/

section Length
variable {K : ℝ} (P : Comparable K)

theorem plane_pair_sq (y v w : R₂) : (P.g y v w) ^ 2 ≤ P.g y v v * P.g y w w := by
  have hn (x : R₂) : 0 ≤ P.g y x x :=
    (mul_nonneg (inv_pos.mpr P.pos).le (sq_nonneg _)).trans (P.bounds y x).1
  exact LinearMap.BilinForm.apply_sq_le_of_symm (P.g y).toBilinForm hn
    ⟨fun v w => P.symm y v w⟩ v w

theorem plane_pair_le (y v w : R₂) : |P.g y v w| ≤ K * ‖v‖ * ‖w‖ := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg P.pos.le (norm_nonneg _)) (norm_nonneg _))
  refine (plane_pair_sq P y v w).trans ?_
  have h₀ : 0 ≤ P.g y w w :=
    (mul_nonneg (inv_pos.mpr P.pos).le (sq_nonneg _)).trans (P.bounds y w).1
  refine (mul_le_mul (P.bounds y v).2 (P.bounds y w).2 h₀
    (mul_nonneg P.pos.le (sq_nonneg _))).trans_eq (by ring)

theorem plane_norm_le (y : R₂) : ‖P.g y‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_bound₂ _ P.pos.le fun v w => plane_pair_le P y v w

theorem root_expand (y r : R₂) : r = ∑ i, P.g y r (Root.frame P y i) • Root.frame P y i := by
  conv_lhs => rw [← (Root.frame P y).sum_repr r]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Module.Basis.dualBasis_apply]
  exact congrArg (· • Root.frame P y i) ((Root.leaf P).dual y i r)

theorem root_coefficient (y r : R₂) (i : Fin 2) :
    |P.g y r (Root.frame P y i)| ≤ √K * ‖r‖ := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have h := plane_pair_sq P y r (Root.frame P y i)
  rw [Bootstrap.Root.ortho P y i i,if_pos rfl,mul_one] at h
  rw [mul_pow,Real.sq_sqrt P.pos.le]
  exact h.trans (P.bounds y r).2

/-- A coordinate component of a covector is bounded by its length. -/
theorem covector_component (f : Planar.Base → R₂ →L[ℝ] ℝ) (y r : R₂) : |f (0,y) r| ≤
    2 * √K * ‖r‖ * Tensor.metricNorm (P.riemannian.flat y) (FixedFace.covector f (0,y)) := by
  have hl : Tensor.metricNorm (P.riemannian.flat y) (FixedFace.covector f (0,y)) = _ :=
    (Root.leaf P).length_eq y (FixedFace.covector f (0,y))
  have hi (i : Fin 2) : |f (0,y) (Root.frame P y i)| ≤
      Tensor.metricNorm (P.riemannian.flat y) (FixedFace.covector f (0,y)) := by
    rw [hl]
    refine le_of_eq_of_le ?_ (PiLp.norm_apply_le _ (fun _ => i))
    exact congrArg norm (InitialCap.words_covector (Root.frame P y) f (0,y) fun _ => i).symm
  have h₀ := (abs_nonneg _).trans (hi 0)
  conv_lhs => rw [root_expand P y r,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (√K * ‖r‖ * Tensor.metricNorm (P.riemannian.flat y)
    (FixedFace.covector f (0,y))) fun i _ => ?_).trans_eq (by simp; ring)
  rw [map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul (root_coefficient P y r i) (hi i) (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- A coordinate component of a bilinear form is bounded by its length. -/
theorem bilinear_component (f : Planar.Base → Chart.Form R₂) (y r e : R₂) : |f (0,y) r e| ≤
    4 * K * ‖r‖ * ‖e‖ * Tensor.metricNorm (P.riemannian.flat y) (FixedFace.bilinear f (0,y)) := by
  have hl : Tensor.metricNorm (P.riemannian.flat y) (FixedFace.bilinear f (0,y)) = _ :=
    (Root.leaf P).length_eq y (FixedFace.bilinear f (0,y))
  set A := Tensor.metricNorm (P.riemannian.flat y) (FixedFace.bilinear f (0,y)) with hA
  have hi (i j : Fin 2) : |f (0,y) (Root.frame P y i) (Root.frame P y j)| ≤ A := by
    rw [hl]
    refine le_of_eq_of_le ?_ (PiLp.norm_apply_le _ (![i,j] : Sharp.Frame.Word (0+2)))
    exact congrArg norm (InitialCap.words_bilinear (Root.frame P y) f (0,y) ![i,j]).symm
  have h₀ := (abs_nonneg _).trans (hi 0 0)
  have hs (v : R₂) : 0 ≤ √K * ‖v‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hj (i : Fin 2) : |f (0,y) (Root.frame P y i) e| ≤ 2 * (√K * ‖e‖ * A) := by
    conv_lhs => rw [root_expand P y e,map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (√K * ‖e‖ * A) fun j _ => ?_).trans_eq (by simp)
    rw [map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul (root_coefficient P y e j) (hi i j) (abs_nonneg _) (hs e)
  conv_lhs => rw [root_expand P y r,map_sum,_root_.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (√K * ‖r‖ * (2 * (√K * ‖e‖ * A))) fun i _ => ?_).trans_eq ?_
  · rw [map_smul,_root_.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul (root_coefficient P y r i) (hj i) (abs_nonneg _) (hs r)
  · have hK := Real.mul_self_sqrt P.pos.le
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linear_combination (4 * ‖r‖ * ‖e‖ * A) * hK

theorem covector_continuous {f : Planar.Base → R₂ →L[ℝ] ℝ} (hf : Continuous fun y => f (0,y)) :
    Continuous fun y => Tensor.metricNorm (P.riemannian.flat y) (FixedFace.covector f (0,y)) := by
  have he : (fun y => Tensor.metricNorm (P.riemannian.flat y) (FixedFace.covector f (0,y))) =
      fun y => √(∑ v : Sharp.Frame.Word (0+1), ‖f (0,y) (Root.frame P y (v 0))‖ ^ 2) := by
    refine funext fun y => ((Root.leaf P).length_eq y (FixedFace.covector f (0,y))).trans ?_
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun v _ => ?_)
    exact congrArg (‖·‖ ^ 2) (InitialCap.words_covector (Root.frame P y) f (0,y) v)
  rw [he]
  exact (continuous_finsetSum _ fun v _ =>
    ((hf.clm_apply (Bootstrap.Root.smooth P (v 0)).continuous).norm.pow 2)).sqrt

theorem bilinear_continuous {f : Planar.Base → Chart.Form R₂} (hf : Continuous fun y => f (0,y)) :
    Continuous fun y => Tensor.metricNorm (P.riemannian.flat y) (FixedFace.bilinear f (0,y)) := by
  have he : (fun y => Tensor.metricNorm (P.riemannian.flat y) (FixedFace.bilinear f (0,y))) =
      fun y => √(∑ v : Sharp.Frame.Word (0+2),
        ‖f (0,y) (Root.frame P y (v 0)) (Root.frame P y (v 1))‖ ^ 2) := by
    refine funext fun y => ((Root.leaf P).length_eq y (FixedFace.bilinear f (0,y))).trans ?_
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun v _ => ?_)
    exact congrArg (‖·‖ ^ 2) (InitialCap.words_bilinear (Root.frame P y) f (0,y) v)
  rw [he]
  exact (continuous_finsetSum _ fun v _ =>
    (((hf.clm_apply (Bootstrap.Root.smooth P (v 0)).continuous).clm_apply
      (Bootstrap.Root.smooth P (v 1)).continuous).norm.pow 2)).sqrt

end Length

/-! ### Second derivatives -/

section Second
variable {K : ℝ} (P : Comparable K) {f β : R₂ → ℝ} {Y : R₂ → R₂}

/-- The second derivative of a function with the differential `β g(Y,·)`. The connection of `g` is
eliminated by its coordinate formula. -/
theorem second_formula (hβ : Differentiable ℝ β) (hY : Differentiable ℝ Y)
    (hf : ContDiff ℝ 2 f) (h : ∀ y e, fderiv ℝ f y e = β y * P.g y (Y y) e) (y r e : R₂) :
    fderiv ℝ (fderiv ℝ f) y r e = fderiv ℝ β y r * P.g y (Y y) e +
      β y * (connectionForm P Y y r e + 1/2 * (fderiv ℝ P.g y r (Y y) e -
        fderiv ℝ P.g y (Y y) r e + fderiv ℝ P.g y e r (Y y))) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have h₁ : HasFDerivAt (fun y => fderiv ℝ f y e) ((fderiv ℝ (fderiv ℝ f) y).flip e) y :=
    (hd.hasFDerivAt.clm_apply (hasFDerivAt_const e y)).congr_fderiv (by ext; simp)
  have hg := (P.smooth.differentiable (by simp) y).hasFDerivAt
  have h₂ := (hβ y).hasFDerivAt.mul
    ((hg.clm_apply (hY y).hasFDerivAt).clm_apply (hasFDerivAt_const e y))
  have he : (fun y => fderiv ℝ f y e) = fun y => β y * P.g y (Y y) e := funext fun y => h y e
  rw [he] at h₁
  have h₃ := DFunLike.congr_fun (h₁.unique h₂) r
  have hc := P.chart.christoffel_lower (mem_univ y) r (Y y) e
  have hn : connectionForm P Y y r e = P.g y (fderiv ℝ Y y r) e +
      P.g y (Chart.christoffel P.g y r (Y y)) e := by
    rw [connectionForm_apply,map_add]
    rfl
  rw [hn,hc]
  refine h₃.trans ?_
  simp
  ring

variable {m : ℝ}

/-- The bound of the second derivative by the logarithmic derivative of `β`, the intrinsic
derivative of `Y` and the derivative of the metric. -/
theorem second_bound (hβ : Differentiable ℝ β) (hY : Differentiable ℝ Y) (hf : ContDiff ℝ 2 f)
    (h : ∀ y e, fderiv ℝ f y e = β y * P.g y (Y y) e) (y : R₂) (h₀ : 0 < β y) (h₁ : β y ≤ K)
    (h₂ : ∀ e, |fderiv ℝ f y e| ≤ K * ‖e‖) (hm : ∀ r, |fderiv ℝ β y r| ≤ β y * (m * ‖r‖))
    (r e : R₂) :
    |fderiv ℝ (fderiv ℝ f) y r e| ≤ (K * m + 4 * K^2 * Tensor.metricNorm (P.riemannian.flat y)
      (FixedFace.bilinear (fun z => connectionForm P Y z.2) (0,y)) +
        2 * K^2 * ‖fderiv ℝ P.g y‖) * ‖r‖ * ‖e‖ := by
  have hK := P.pos
  set A := Tensor.metricNorm (P.riemannian.flat y)
    (FixedFace.bilinear (fun z => connectionForm P Y z.2) (0,y))
  set G := ‖fderiv ℝ P.g y‖
  have hw : ‖β y • Y y‖ ≤ K^2 := by
    rcases (norm_nonneg (β y • Y y)).eq_or_lt with hz | hz
    · rw [← hz]
      positivity
    · have hs : P.g y (β y • Y y) (β y • Y y) = fderiv ℝ f y (β y • Y y) := by
        rw [h,show P.g y (β y • Y y) = β y • P.g y (Y y) from map_smul _ _ _]
        rfl
      have hb := (P.bounds y (β y • Y y)).1
      rw [hs] at hb
      have hc := hb.trans ((le_abs_self _).trans (h₂ (β y • Y y)))
      rw [inv_mul_le_iff₀ hK,sq] at hc
      have hd : ‖β y • Y y‖ * ‖β y • Y y‖ ≤ K^2 * ‖β y • Y y‖ := hc.trans_eq (by ring)
      exact le_of_mul_le_mul_right hd hz
  have hG (u v w : R₂) : |fderiv ℝ P.g y u v w| ≤ G * ‖u‖ * ‖v‖ * ‖w‖ :=
    ((fderiv ℝ P.g y u).le_opNorm₂ v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((fderiv ℝ P.g y).le_opNorm u) (norm_nonneg _)) (norm_nonneg _))
  have hr := norm_nonneg r
  have he := norm_nonneg e
  have hG₀ : 0 ≤ G := norm_nonneg _
  have t₁ : |fderiv ℝ β y r * P.g y (Y y) e| ≤ K * m * ‖r‖ * ‖e‖ := by
    rw [abs_mul]
    have hq : |P.g y (Y y) e| * β y ≤ K * ‖e‖ := by
      rw [← abs_of_pos h₀,← abs_mul,mul_comm,← h]
      exact h₂ e
    have hm₀ : 0 ≤ m * ‖r‖ := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hm r)) h₀
    calc _ ≤ (β y * (m * ‖r‖)) * |P.g y (Y y) e| :=
          mul_le_mul_of_nonneg_right (hm r) (abs_nonneg _)
      _ = (|P.g y (Y y) e| * β y) * (m * ‖r‖) := by ring
      _ ≤ (K * ‖e‖) * (m * ‖r‖) := mul_le_mul_of_nonneg_right hq hm₀
      _ = _ := by ring
  have t₂ : |β y * connectionForm P Y y r e| ≤ 4 * K^2 * A * ‖r‖ * ‖e‖ := by
    rw [abs_mul,abs_of_pos h₀]
    have hc := bilinear_component P (fun z => connectionForm P Y z.2) y r e
    calc _ ≤ K * (4 * K * ‖r‖ * ‖e‖ * A) :=
          mul_le_mul h₁ hc (abs_nonneg _) hK.le
      _ = _ := by ring
  have t₃ (L : ℝ) (hL : |L| ≤ G * ‖Y y‖ * ‖r‖ * ‖e‖) :
      |β y * L| ≤ K^2 * G * ‖r‖ * ‖e‖ := by
    rw [abs_mul,abs_of_pos h₀]
    have hn : ‖β y • Y y‖ = β y * ‖Y y‖ := by rw [norm_smul,Real.norm_of_nonneg h₀.le]
    rw [hn] at hw
    calc _ ≤ β y * (G * ‖Y y‖ * ‖r‖ * ‖e‖) := mul_le_mul_of_nonneg_left hL h₀.le
      _ = (β y * ‖Y y‖) * (G * ‖r‖ * ‖e‖) := by ring
      _ ≤ K^2 * (G * ‖r‖ * ‖e‖) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = _ := by ring
  have s₁ := t₃ _ ((hG r (Y y) e).trans_eq (by ring))
  have s₂ := t₃ _ ((hG (Y y) r e).trans_eq (by ring))
  have s₃ := t₃ _ ((hG e r (Y y)).trans_eq (by ring))
  rw [second_formula P hβ hY hf h y r e]
  have hs : fderiv ℝ β y r * P.g y (Y y) e + β y * (connectionForm P Y y r e +
      1/2 * (fderiv ℝ P.g y r (Y y) e - fderiv ℝ P.g y (Y y) r e + fderiv ℝ P.g y e r (Y y))) =
    fderiv ℝ β y r * P.g y (Y y) e + β y * connectionForm P Y y r e +
      1/2 * (β y * fderiv ℝ P.g y r (Y y) e - β y * fderiv ℝ P.g y (Y y) r e +
        β y * fderiv ℝ P.g y e r (Y y)) := by ring
  rw [hs]
  have hp : 0 ≤ K^2 * G * ‖r‖ * ‖e‖ := by positivity
  rw [abs_le] at t₁ t₂ s₁ s₂ s₃ ⊢
  constructor <;> nlinarith [t₁.1,t₁.2,t₂.1,t₂.2,s₁.1,s₁.2,s₂.1,s₂.2,s₃.1,s₃.2,hp]

theorem connectionForm_continuous (hY : ContDiff ℝ ∞ Y) :
    Continuous fun y => connectionForm P Y y := by
  have h₁ := (hY.continuous_fderiv (by simp))
  have h₂ := (ContinuousLinearMap.flipₗᵢ ℝ R₂ R₂ R₂).continuous.comp
    (contDiffOn_univ.mp P.chart.smooth_christoffel).continuous
  exact P.smooth.continuous.clm_comp (h₁.add (h₂.clm_apply hY.continuous))

end Second

/-! ### Sums in L² -/

/-- A finite combination with nonnegative coefficients of functions of size B in `L²`. -/
theorem combination_bound {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [Fintype ι] {μ : Measure α} {F : α → E} {a : ι → ℝ} {f : ι → α → ℝ} {B : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hB₀ : 0 ≤ B) (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hF : ∀ x, ‖F x‖ ≤ ∑ i, a i * f i x) (hB : ∀ i, eLpNorm (f i) 2 μ ≤ ENNReal.ofReal B) :
    eLpNorm F 2 μ ≤ ENNReal.ofReal ((∑ i, a i) * B) := by
  have hs : (fun x => ∑ i, a i * f i x) = ∑ i, a i • f i := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine (eLpNorm_mono_real hF).trans ?_
  rw [hs]
  refine (eLpNorm_sum_le (fun i _ => (hf i).const_smul (a i)) (by norm_num)).trans ?_
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha i) hB₀]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [eLpNorm_const_smul,ENNReal.ofReal_mul (ha i),Real.enorm_of_nonneg (ha i)]
  exact mul_le_mul_right (hB i) _

end Curvature.Strategy.Provisional
