import Curvature.Weighted.Products.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The derivative of a radially weighted field

Preparation for `sc:weighted:products` (5). The gradient is a Hilbert
tuple. Its first term uses each first-order multi-index exactly once.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

namespace Curvature.Weighted
open Sobolev Mixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Region} {f : X → E} {δ : ℝ}

def powWeight (t : ℝ) (f : X → E) (x : X) := weight x ^ t • f x

def firstWeight (δ : ℝ) : ℝ := -δ - 1 / 2

def gradient (Ω : Region) (f : X → E) (x : X) : Gradient 3 E :=
  WithLp.toLp 2 fun i => derivative Ω (unitIndex i) f x

theorem powWeight_norm (t : ℝ) (f : X → E) (x : X) :
    ‖powWeight t f x‖ = weight x ^ t * ‖f x‖ := by
  rw [powWeight, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos (weight_pos x) _).le]

theorem powWeight_smooth (t : ℝ) :
    ContDiff ℝ ∞ (fun x => weight x ^ t) :=
  weight_smooth.rpow_const_of_ne fun x => (weight_pos x).ne'

theorem norm_le_weight (x : X) : ‖x‖ ≤ weight x := by
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem weight_derivative (x : X) (v : X) :
    fderiv ℝ weight x v = ⟪x, v⟫_ℝ / weight x := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_add (1 : ℝ)).sqrt
    (by dsimp; positivity)
  have he : fderiv ℝ weight x = (1 / (2 * weight x)) •
      (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ X)) := hd.fderiv
  rw [he, smul_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, two_smul]
  ring

theorem powWeight_derivative (t : ℝ) (x : X) (i : Fin 3) :
    fderiv ℝ (fun y => weight y ^ t) x (axis i) =
      t * weight x ^ (t - 1) * ((weight x)⁻¹ • x : X) i := by
  have hd := (weight_smooth.differentiable (by simp) x).hasFDerivAt.rpow_const
    (p := t) (.inl (weight_pos x).ne')
  rw [hd.fderiv, smul_apply, weight_derivative, smul_eq_mul]
  simp [axis, EuclideanSpace.inner_single_right, div_eq_mul_inv, mul_comm]

theorem LocalSobolev.weak_gradient (hf : LocalSobolev Ω 1 f) :
    HasWeakGradient Ω f (gradient Ω f) :=
  ⟨hf.localL2.locallyIntegrable, fun i => hf.first_weak i⟩

theorem weighted_zero_eq (Ω : Region) (δ : ℝ) (f : X → E) :
    weightedPartial Ω δ 0 f = powWeight (firstWeight δ - 1) f := by
  have h : exponent δ 0 = firstWeight δ - 1 := by
    simp only [exponent, degree_zero, Nat.cast_zero, firstWeight]
    ring
  funext x
  rw [weightedPartial, derivative_zero, factor, h, powWeight]

theorem weighted_first_eq (Ω : Region) (δ : ℝ) (f : X → E) (i : Fin 3) :
    weightedPartial Ω δ (unitIndex i) f =
      fun x => powWeight (firstWeight δ) (gradient Ω f) x i := by
  have h : exponent δ (unitIndex i) = firstWeight δ := by
    simp only [exponent, degree_unit, Nat.cast_one, firstWeight]
    ring
  funext x
  rw [weightedPartial, factor, h]
  rfl

theorem powWeight_div (t : ℝ) (f : X → E) :
    (fun x => (weight x)⁻¹ • powWeight t f x) = powWeight (t - 1) f := by
  funext x
  rw [powWeight, powWeight, smul_smul, Real.rpow_sub_one (weight_pos x).ne', div_eq_mul_inv,
    mul_comm]

/-- The extra gradient term after multiplication by the weight. -/
def weightError (t : ℝ) (f : X → E) (x : X) : Gradient 3 E :=
  WithLp.toLp 2 fun i => fderiv ℝ (fun y => weight y ^ t) x (axis i) • f x

theorem LocalSobolev.weak_powWeight (hf : LocalSobolev Ω 1 f) (t : ℝ) :
    HasWeakGradient Ω (powWeight t f)
      (powWeight t (gradient Ω f) + weightError t f) :=
  hf.weak_gradient.mul_cutoff (powWeight_smooth t).contDiffOn

theorem weightError_bound (t : ℝ) (f : X → E) (x : X) :
    ‖weightError t f x‖ ≤ |t| * ‖powWeight (t - 1) f x‖ := by
  have hw := weight_pos x
  let v : X := (weight x)⁻¹ • x
  have hv : ‖v‖ ≤ 1 := by
    rw [show v = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hw, mul_one]
    exact norm_le_weight x
  have he : ‖weightError t f x‖ = |t| * ‖powWeight (t - 1) f x‖ * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [gradient_norm_sq, mul_pow, PiLp.norm_sq_eq_of_L2 _ v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖fderiv ℝ (fun y => weight y ^ t) x (axis i) • f x‖ ^ 2 = _
    rw [powWeight_derivative, norm_smul, norm_mul, norm_mul, Real.norm_eq_abs t,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hw _).le, powWeight_norm]
    unfold v
    ring
  rw [he]
  exact mul_le_of_le_one_right (by positivity) hv

theorem weightError_measurable (t : ℝ) {μ : Measure X} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (weightError t f) μ := by
  have hc : Continuous (fun z : X × E =>
      (WithLp.toLp 2 fun i => fderiv ℝ (fun y => weight y ^ t) z.1 (axis i) • z.2
        : Gradient 3 E)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => E)).comp (continuous_pi fun i =>
      ((((powWeight_smooth t).continuous_fderiv (by simp)).comp
        continuous_fst).clm_apply continuous_const).smul continuous_snd)
  exact hc.comp_aestronglyMeasurable (aestronglyMeasurable_id.prodMk hf)

variable [CompleteSpace E]

theorem MemWeighted.zero_mem (hf : MemWeighted ⊤ 1 δ f) :
    MemLp (powWeight (firstWeight δ - 1) f) 2 := by
  rw [← weighted_zero_eq ⊤, ← vol_top]
  exact hf.partial_mem (zeroIndex 1)

omit [CompleteSpace E] in
theorem MemWeighted.zero_bound (hf : MemWeighted ⊤ 1 δ f) :
    eLpNorm (powWeight (firstWeight δ - 1) f) 2 volume ≤ weightedNorm ⊤ 1 δ f := by
  rw [← weighted_zero_eq ⊤, ← vol_top]
  exact hf.partial_le (by simp)

theorem MemWeighted.gradient_mem (hf : MemWeighted ⊤ 1 δ f) :
    MemLp (powWeight (firstWeight δ) (gradient ⊤ f)) 2 := by
  apply memLp_piLp_iff.mpr
  intro i
  rw [← weighted_first_eq, ← vol_top]
  exact hf.partial_mem ⟨unitIndex i, mem_indices.mpr (by simp)⟩

theorem MemWeighted.gradient_bound (hf : MemWeighted ⊤ 1 δ f) :
    eLpNorm (powWeight (firstWeight δ) (gradient ⊤ f)) 2 volume ≤ weightedNorm ⊤ 1 δ f := by
  let e : Fin 3 ↪ JetIndex 1 := by
    refine ⟨fun i => ⟨unitIndex i, mem_indices.mpr (by simp)⟩, ?_⟩
    intro i j he
    have hi : unitIndex i i = unitIndex j i := congrArg (fun a : JetIndex 1 => a.val i) he
    by_contra hn
    simp [unitIndex, hn] at hi
  apply le_of_sq_eNorm
  rw [weightedNorm_sq, normSq, ← vol_top]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset
    (Finset.subset_univ (Finset.univ.map e)))
  rw [Finset.sum_map]
  change _ ≤ ∑ i, eLpNorm (weightedPartial ⊤ δ (unitIndex i) f) 2 (vol ⊤) ^ 2
  have hm (i : Fin 3) : AEMeasurable (fun x => ‖weightedPartial ⊤ δ (unitIndex i) f x‖ₑ ^ 2)
      (vol ⊤) := (hf.partial_mem (e i)).1.enorm.pow_const _
  simp only [eLpNorm_two_sq]
  rw [← lintegral_finsetSum' _ (fun i _ => hm i)]
  apply le_of_eq
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), gradient_norm_sq,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, weighted_first_eq]

theorem MemWeighted.powWeight_gradient (hf : MemWeighted ⊤ 1 δ f) :
    let t := firstWeight δ
    let D := powWeight t (gradient ⊤ f) + weightError t f
    HasWeakGradient ⊤ (powWeight t f) D ∧ MemLp D 2 ∧
      eLpNorm D 2 volume ≤ eLpNorm (powWeight t (gradient ⊤ f)) 2 volume +
        ENNReal.ofReal |t| * eLpNorm (powWeight (t - 1) f) 2 volume := by
  have hm : AEStronglyMeasurable f volume := by
    rw [← vol_top]
    exact hf.1.localL2.aestronglyMeasurable
  have he := weightError_measurable (firstWeight δ) hm
  have hb := Eventually.of_forall (weightError_bound (firstWeight δ) f) (f := ae volume)
  exact ⟨hf.1.weak_powWeight _, hf.gradient_mem.add (hf.zero_mem.of_le_mul he hb),
    (eLpNorm_add_le hf.gradient_mem.1 he (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add_right (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hb 2) _)⟩

end Curvature.Weighted
