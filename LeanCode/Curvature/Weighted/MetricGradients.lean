import Curvature.Weighted.MetricGradients.Ordered

/-!
# Weighted first derivative estimates

Lemma `st:fd005-1:metric-gradients`. All assertions use the extended
norm, so a finite upper bound proves actual integrability. The target
may be any finite-dimensional real inner-product space, including the
restriction to real scalars of a complex Euclidean space.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted

open Sobolev

/-- Interpolation between two and six with no dimensional constant. -/
theorem three_between {Z E : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] {f : Z → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 3 μ ≤ eLpNorm f 2 μ ^ (1/2:ℝ) * eLpNorm f 6 μ ^ (1/2:ℝ) := by
  let F := fun x => ‖f x‖ₑ ^ (1/2:ℝ)
  have he : F * F = fun x => ‖f x‖ₑ := by
    funext x
    rw [Pi.mul_apply,show F x = _ from rfl,← ENNReal.rpow_add_of_nonneg _ _ (by norm_num)
      (by norm_num),show (1/2:ℝ)+1/2 = 1 by norm_num,ENNReal.rpow_one]
  have hm : AEMeasurable F μ := hf.enorm.pow_const _
  have H := size_product_le (p := 4) (q := 12) (r := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hm
  rw [he,size_enorm μ (by norm_num),ENNReal.ofReal_ofNat] at H
  refine H.trans_eq ?_
  have eq (p : ℝ) (hp : 0 < p) :
      size μ (2*p) F = eLpNorm f (ENNReal.ofReal p) μ ^ (1/2:ℝ) := by
    rw [← size_enorm μ hp]
    simp only [size,F,← ENNReal.rpow_mul,show (1/2:ℝ)*(2*p) = p by ring,
      show 1/(2*p) = (1/p)*(1/2) by ring]
  simpa only [show (2:ℝ)*2 = 4 by norm_num,show (2:ℝ)*6 = 12 by norm_num,
    ENNReal.ofReal_ofNat] using congrArg₂ (· * ·) (eq 2 (by norm_num)) (eq 6 (by norm_num))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : X → E}

theorem ordered_zero_norm (u : X → E) (x : X) : ‖ordered ⊤ 0 u x‖ = ‖u x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  simp

theorem ordered_two_sq (u : X → E) :
    orderedAt weight ⊤ 2 (-1/2) u ^ 2 =
      eLpNorm (fun x => (weight x)⁻¹ • u x) 2 volume ^ 2 +
      eLpNorm (ordered ⊤ 1 u) 2 volume ^ 2 +
      eLpNorm (fun x => weight x • ordered ⊤ 2 u x) 2 volume ^ 2 := by
  have he : eLpNorm (fun x => (weight x)⁻¹ • ordered ⊤ 0 u x) 2 volume =
      eLpNorm (fun x => (weight x)⁻¹ • u x) 2 volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => by rw [norm_smul,norm_smul,ordered_zero_norm])
  rw [orderedAt,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero,Fin.sum_univ_three]
  norm_num [vol_top,Real.rpow_neg_one]
  rw [← he]
  rfl

variable [CompleteSpace E]

theorem LocalSobolev.h2_array (hu : LocalSobolev ⊤ 2 u) :
    let N := weightedNorm ⊤ 2 (-1/2) u
    let B := eLpNorm (fun x => (weight x)⁻¹ • u x) 2 volume ^ 2 +
      eLpNorm (ordered ⊤ 1 u) 2 volume ^ 2 +
      eLpNorm (fun x => weight x • ordered ⊤ 2 u x) 2 volume ^ 2
    N ^ 2 ≤ B ∧ B ≤ 2 * N ^ 2 := by
  dsimp only
  rw [← ordered_two_sq]
  obtain ⟨hl,hh⟩ := ordered_weight_comparison hu (-1/2)
  refine ⟨pow_le_pow_left₀ (zero_le) hl 2,(pow_le_pow_left₀ (zero_le) hh 2).trans_eq ?_⟩
  rw [mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
  norm_num [Nat.factorial]

theorem MemWeighted.metric_two (hu : MemWeighted ⊤ 2 (-1/2) u) :
    eLpNorm (ordered ⊤ 1 u) 2 volume ≤ weightedNorm ⊤ 2 (-1/2) u := by
  have H := (hu.of_le (by norm_num : 1 ≤ 2)).gradient_bound
  rw [weighted_gradient_eq_ordered] at H
  have he : firstWeight (-1/2) = 0 := by norm_num [firstWeight]
  rw [he,show powWeight 0 (ordered ⊤ 1 u) = ordered ⊤ 1 u by
    funext x; simp [powWeight]] at H
  exact H.trans (weightedNorm_mono_order (by norm_num) _ _ _)

theorem LocalSobolev.metric_second_bound (hu : LocalSobolev ⊤ 2 u) :
    eLpNorm (fun x => weight x • ordered ⊤ 2 u x) 2 volume ≤
      ENNReal.ofReal (√2) * weightedNorm ⊤ 2 (-1/2) u := by
  have H := (ordered_weight_comparison hu (-1/2)).2
  have he : (2 : ℕ).factorial = 2 := rfl
  rw [he,Nat.cast_ofNat] at H
  refine le_trans ?_ H
  apply le_of_sq_eNorm
  rw [ordered_two_sq]
  exact le_add_self

theorem LocalSobolev.metric_second (hu : LocalSobolev ⊤ 2 u) :
    eLpNorm (gradient ⊤ (ordered ⊤ 1 u)) 2 volume ≤
      eLpNorm (fun x => weight x • ordered ⊤ 2 u x) 2 volume ∧
    eLpNorm (fun x => weight x • gradient ⊤ (ordered ⊤ 1 u) x) 2 volume =
      eLpNorm (fun x => weight x • ordered ⊤ 2 u x) 2 volume := by
  have H := hu.ordered_two_norm
  rw [vol_top] at H
  constructor
  · apply eLpNorm_mono_ae
    filter_upwards [H] with x hx
    rw [hx,norm_smul,Real.norm_of_nonneg (weight_pos x).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one x)
  · apply eLpNorm_congr_norm_ae
    filter_upwards [H] with x hx
    rw [norm_smul,norm_smul,hx]

theorem MemWeighted.metric_second_mem (hu : MemWeighted ⊤ 2 (-1/2) u) :
    MemLp (fun x => (weight x)⁻¹ • u x) 2 ∧
    MemLp (ordered ⊤ 2 u) 2 ∧ MemLp (fun x => weight x • ordered ⊤ 2 u x) 2 := by
  have hm := (hu.1.ordered_local (le_refl 2)).aestronglyMeasurable
  rw [vol_top] at hm
  have hs : MemLp (fun x => weight x • ordered ⊤ 2 u x) 2 :=
    ⟨weight_smooth.continuous.aestronglyMeasurable.smul hm,
      hu.1.metric_second_bound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩
  have h₀ := (hu.of_le (by norm_num : 1 ≤ 2)).zero_mem
  refine ⟨?_,hs.mono hm (.of_forall fun x => ?_),hs⟩
  · have he : powWeight (firstWeight (-1/2) - 1) u = fun x => (weight x)⁻¹ • u x := by
      funext x
      norm_num [powWeight,firstWeight,Real.rpow_neg_one]
    rwa [he] at h₀
  · rw [norm_smul,Real.norm_of_nonneg (weight_pos x).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (weight_ge_one x)

omit [CompleteSpace E] in
theorem powWeight_zero (u : X → E) : powWeight 0 u = u := by
  funext x
  simp [powWeight]

omit [CompleteSpace E] in
theorem powWeight_one (u : X → E) : powWeight 1 u = fun x => weight x • u x := by
  funext x
  simp [powWeight]

section RealInner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {f : X → F}

/-- The two instances of the weighted product estimate needed for the
first array. At power zero this is the homogeneous Sobolev inequality. -/
theorem MemWeighted.six_zero_one (hf : MemWeighted ⊤ 1 (-3/2) f) :
    eLpNorm f 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm (gradient ⊤ f) 2 volume ∧
    eLpNorm (fun x => weight x • f x) 6 volume ≤ ENNReal.ofReal S₃ *
      (eLpNorm (fun x => weight x • gradient ⊤ f x) 2 volume + eLpNorm f 2 volume) := by
  have ha := (hf.mono_weight (by norm_num : (-3/2:ℝ) ≤ -1/2)).six.2
  have hb := hf.six.2
  constructor
  · simpa only [firstA,firstWeight,show (-(-1/2)-1/2:ℝ) = 0 by norm_num,
      powWeight_zero,abs_zero,ENNReal.ofReal_zero,zero_mul,add_zero] using ha
  · simpa only [firstA,firstWeight,show (-(-3/2)-1/2:ℝ) = 1 by norm_num,sub_self,
      powWeight_zero,powWeight_one,abs_one,ENNReal.ofReal_one,one_mul] using hb

theorem MemWeighted.metric_six (hf : MemWeighted ⊤ 2 (-1/2) f) :
    eLpNorm (ordered ⊤ 1 f) 6 volume ≤
      ENNReal.ofReal (√2*S₃) * weightedNorm ⊤ 2 (-1/2) f ∧
    eLpNorm (fun x => weight x • ordered ⊤ 1 f x) 6 volume ≤
      ENNReal.ofReal ((1+√2)*S₃) * weightedNorm ⊤ 2 (-1/2) f := by
  have hD : MemWeighted ⊤ 1 (-3/2) (ordered ⊤ 1 f) := by
    rw [show (-3/2:ℝ) = -1/2 - 1 by norm_num]
    exact hf.ordered_one
  obtain ⟨hl,hu⟩ := hD.six_zero_one
  obtain ⟨hm,he⟩ := hf.1.metric_second
  have hb := hf.1.metric_second_bound
  constructor
  · refine (hl.trans (mul_le_mul_right (hm.trans hb) _)).trans_eq ?_
    rw [mul_comm (√2),ENNReal.ofReal_mul S₃_pos.le,mul_assoc]
  · rw [he] at hu
    refine (hu.trans (mul_le_mul_right (add_le_add hb hf.metric_two) _)).trans_eq ?_
    rw [mul_comm (1+√2),ENNReal.ofReal_mul S₃_pos.le,ENNReal.ofReal_add zero_le_one
      (Real.sqrt_nonneg _),ENNReal.ofReal_one,mul_assoc,add_mul,one_mul,add_comm]

theorem MemWeighted.metric_three (hf : MemWeighted ⊤ 2 (-1/2) f) :
    eLpNorm (ordered ⊤ 1 f) 3 volume ≤
      ENNReal.ofReal ((√2*S₃) ^ (1/2:ℝ)) * weightedNorm ⊤ 2 (-1/2) f := by
  have hm := (hf.1.ordered_local (by norm_num : 1 ≤ 2)).aestronglyMeasurable
  rw [vol_top] at hm
  refine ((three_between hm).trans (mul_le_mul' (ENNReal.rpow_le_rpow hf.metric_two (by norm_num))
    (ENNReal.rpow_le_rpow hf.metric_six.1 (by norm_num)))).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) S₃_pos.le) (by norm_num),mul_left_comm,
    ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2 = 1 by norm_num,ENNReal.rpow_one]

theorem MemWeighted.metric_gradients (hf : MemWeighted ⊤ 2 (-1/2) f) :
    let N := weightedNorm ⊤ 2 (-1/2) f
    let D := ordered ⊤ 1 f
    let wD := fun x => weight x • D x
    eLpNorm D 2 volume ≤ N ∧
    eLpNorm D 6 volume ≤ ENNReal.ofReal (√2*S₃) * N ∧
    eLpNorm D 3 volume ≤ ENNReal.ofReal ((√2*S₃) ^ (1/2:ℝ)) * N ∧
    eLpNorm wD 6 volume ≤ ENNReal.ofReal ((1+√2)*S₃) * N ∧
    MemLp D 2 ∧ MemLp D 6 ∧ MemLp D 3 ∧ MemLp wD 6 := by
  have hm := (hf.1.ordered_local (by norm_num : 1 ≤ 2)).aestronglyMeasurable
  rw [vol_top] at hm
  have hb (C : ℝ) := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hf.2
  exact ⟨hf.metric_two,hf.metric_six.1,hf.metric_three,hf.metric_six.2,
    ⟨hm,hf.metric_two.trans_lt hf.2⟩,⟨hm,hf.metric_six.1.trans_lt (hb _)⟩,
    ⟨hm,hf.metric_three.trans_lt (hb _)⟩,
    ⟨weight_smooth.continuous.aestronglyMeasurable.smul hm,hf.metric_six.2.trans_lt (hb _)⟩⟩

end RealInner
end Curvature.Weighted
