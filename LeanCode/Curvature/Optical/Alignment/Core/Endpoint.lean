import Curvature.Optical.Alignment.Core.Planar

/-!
# The supremum of a cut function on a planar family

Steps 1 to 3 of the proof of Lemma `st:fd115-3:core` in planar labels. Let `F` be smooth on `[0,T]
× ℝ²`. Suppose that the cut functions `ϑ_mF` and the frame derivatives of `F` are bounded by r in
`L²(dy)` at every time and that the cut frame derivatives `ϑ₀∂_{e_b}F` have block norm at most r.
Then `|ϑ₀F|` is at most `C r` on the whole family, where C depends only on `K` and `Λ`.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space)
open AngularCutoff.Translated (graphConstant)
open Fourier.ProductL2 (slice slice_eq)
open Massive.Arrays (bulkCost)
open Massive.Multiplier (cost cost_pos)
open Planar.Bands (fixedRealFourier realFourier)
open Sharp (Cutoff kernelConstant kernelConstant_pos slab time)
open Sharp.Frame (Smooth Word)
open Sharp.Frame.SlabField (coordinate smooth_coordinate)
open Sobolev (Gradient axis classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S T : ℝ}

/-! ### The cutoffs -/

section Cutoffs
variable {X : ℝ → R₂ → Space} {J : ℝ → R₂ → ℝ} {x₀ : Space} {ϑ : ℕ → R₂ → ℝ}
  (H : GraphCutoffs K Λ S X J x₀ ϑ)
include H

theorem GraphCutoffs.constant_nonneg : 0 ≤ graphConstant K Λ :=
  (add_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)).trans
    (H.derivatives 0 (by norm_num) 0)

theorem GraphCutoffs.gradient_le {m : ℕ} (hm : m ≤ 3) (y : R₂) :
    ‖classicalGradient (ϑ m) y‖ ≤ 2 * graphConstant K Λ := by
  have h := H.derivatives m hm y
  have h₁ : ‖fderiv ℝ (ϑ m) y‖ ≤ graphConstant K Λ := by
    linarith [abs_nonneg (ϑ m y),norm_nonneg (fderiv ℝ (fderiv ℝ (ϑ m)) y)]
  refine (FixedFace.Traces.gradient_norm (ϑ m) y).trans ?_
  have h₂ : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact mul_le_mul h₂ h₁ (norm_nonneg _) (by norm_num)

/-- The product of two consecutive cutoffs. -/
theorem GraphCutoffs.nested_mul (m : ℕ) (y : R₂) : ϑ (m+1) y * ϑ m y = ϑ m y := by
  by_cases hy : y ∈ tsupport (ϑ m)
  · rw [H.nested m y hy,one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]

/-- The coordinate derivatives of a cutoff are multipliers of the block norm. -/
theorem GraphCutoffs.derivative_coefficient {m : ℕ} (hm : m ≤ 3) (a : Fin 2) :
    SliceCoefficient T (fun z => fderiv ℝ (ϑ m) z.2 (axis a))
      (graphConstant K Λ + 2 * graphConstant K Λ * √(graphConstant K Λ)) := by
  have hG := H.constant_nonneg
  have hs : ContDiff ℝ ∞ fun y => fderiv ℝ (ϑ m) y (axis a) :=
    ((H.smooth m).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h₀ (y : R₂) : ‖fderiv ℝ (ϑ m) y (axis a)‖ ≤ graphConstant K Λ := by
    have h := H.derivatives m hm y
    refine ((fderiv ℝ (ϑ m) y).le_opNorm (axis a)).trans ?_
    rw [Sobolev.norm_axis,mul_one]
    linarith [abs_nonneg (ϑ m y),norm_nonneg (fderiv ℝ (fderiv ℝ (ϑ m)) y)]
  have hd : Differentiable ℝ (fderiv ℝ (ϑ m)) :=
    ((H.smooth m).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h₁ (y : R₂) : ‖fderiv ℝ (fun y => fderiv ℝ (ϑ m) y (axis a)) y‖ ≤ graphConstant K Λ := by
    have h := H.derivatives m hm y
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg
      (fderiv ℝ (fderiv ℝ (ϑ m)) y)) fun w => ?_) (by
        linarith [abs_nonneg (ϑ m y),norm_nonneg (fderiv ℝ (ϑ m) y)] :
          ‖fderiv ℝ (fderiv ℝ (ϑ m)) y‖ ≤ graphConstant K Λ)
    rw [fderiv_clm_apply (hd y) (differentiableAt_const _)]
    simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,zero_add,
      ContinuousLinearMap.flip_apply]
    refine ((fderiv ℝ (fderiv ℝ (ϑ m)) y w).le_opNorm (axis a)).trans ?_
    rw [Sobolev.norm_axis,mul_one]
    exact (fderiv ℝ (fderiv ℝ (ϑ m)) y).le_opNorm w
  have h₂ : Function.support (fun y => ‖classicalGradient (fun y => fderiv ℝ (ϑ m) y (axis a)) y‖) ⊆
      tsupport (ϑ m) := fun y hy => by
    by_contra h
    refine hy (norm_eq_zero.mpr (PiLp.ext fun b => ?_))
    have he : (fun y => fderiv ℝ (ϑ m) y (axis a)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (ϑ m)).isOpen_compl.mem_nhds h] with z hz
      rw [fderiv_of_notMem_tsupport ℝ hz]
      rfl
    change fderiv ℝ (fun y => fderiv ℝ (ϑ m) y (axis a)) y (axis b) = 0
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl
  refine ⟨fun _ _ => hs.of_le (by exact_mod_cast le_top),fun t _ => ?_⟩
  rw [ENNReal.ofReal_add hG (by positivity)]
  refine add_le_add ?_ ?_
  · rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall h₀)
  · rw [← eLpNorm_norm]
    refine support_two (by positivity) hG h₂ (H.area m hm) fun y => ?_
    rw [abs_of_nonneg (norm_nonneg _)]
    refine (FixedFace.Traces.gradient_norm _ y).trans ?_
    have h₃ : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact mul_le_mul h₃ (h₁ y) (norm_nonneg _) (by norm_num)

/-- The cut components of the coordinate fields are multipliers of the block norm. -/
theorem GraphCutoffs.coordinate_coefficient (A : Planar.Geometry K T) (hc : A.Coordinates)
    (hK : 0 ≤ K) {m : ℕ} (hm : m ≤ 3) (a b : Fin 2) :
    SliceCoefficient T (fun z => ϑ m z.2 * (A.e z.1 z.2).repr (axis a) b)
      (cutEntryCost K Λ 1 * K) := by
  have h (t : ℝ) (ht : t ∈ Icc 0 T) := cut_entry (A.leaf t ht) H hm
    (B := fun y => coordinate a (t,y))
    (fun I J => contDiffOn_univ.mp ((smooth_coordinate (T := T) a I J).comp
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨ht,hx⟩)) hK
    ((leaf_le_slab A (coordinate a) ht).trans (coordinate_bound A hc a)) fun _ => b
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun y => ((A.leaf t ht).list (fun y => ϑ m y • coordinate a (t,y)) y) fun _ => b) =
        fun y => ϑ m y * (A.e t y).repr (axis a) b := funext fun y => by
    have h₂ : (A.leaf t ht).list (fun y => ϑ m y • coordinate a (t,y)) y =
        ϑ m y • (A.leaf t ht).list (fun y => coordinate a (t,y)) y :=
      map_smul (Sharp.Frame.components ((A.leaf t ht).e y) 1 0) _ _
    rw [h₂,PiLp.smul_apply,smul_eq_mul]
    exact congrArg (ϑ m y * ·) (coordinate_list (A.leaf t ht) a b t y)
  refine ⟨fun t ht => ?_,fun t ht => ?_⟩
  · have h₁ := (h t ht).1
    rw [he t ht] at h₁
    exact h₁.of_le (by exact_mod_cast le_top)
  · have h₁ := (h t ht).2.2
    rw [he t ht] at h₁
    exact h₁

end Cutoffs

/-! ### The cut function -/

/-- The constant of the endpoint estimate in planar labels. -/
def endpointCost (K Λ : ℝ) : ℝ := kernelConstant 1 * (1 + 2 * (cost * (graphConstant K Λ +
  2 * graphConstant K Λ * √(graphConstant K Λ)) * (bulkCost (1/2) *
    (1 + (4*K + 2 * graphConstant K Λ))) + 2 * (cost * (cutEntryCost K Λ 1 * K))))

section Function
variable (A : Planar.Geometry K T) (hc : A.Coordinates) (hK : 0 ≤ K)
  {X : ℝ → R₂ → Space} {J : ℝ → R₂ → ℝ} {x₀ : Space} {ϑ : ℕ → R₂ → ℝ}
  (H : GraphCutoffs K Λ S X J x₀ ϑ) {F : ℝ × R₂ → ℝ} (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ univ))
  {r : ℝ} (hr : 0 ≤ r) (h₂ : ∀ m ≤ 3, ∀ t ∈ Icc 0 T,
    eLpNorm (fun y => ϑ m y * F (t,y)) 2 volume ≤ ENNReal.ofReal r)
  (h₃ : ∀ t ∈ Icc 0 T, eLpNorm (fun y =>
    √(∑ b, fderiv ℝ (fun y => F (t,y)) y (A.e t y b) ^ 2)) 2 volume ≤ ENNReal.ofReal r)
  (C : Cutoff)
include hc hK H hF hr h₂ h₃

/-- Step 1: the slices of `ϑ₁F` are bounded in `H¹(dy)`. -/
theorem cut_slices {t : ℝ} (ht : t ∈ Icc 0 T) :
    eLpNorm (classicalGradient fun y => ϑ 1 y * F (t,y)) 2 volume ≤
      ENNReal.ofReal ((4*K + 2 * graphConstant K Λ) * r) := by
  have hG := H.constant_nonneg
  have hs : ContDiff ℝ ∞ fun y => F (t,y) := slice_smooth hF ht
  let s : R₂ → ℝ := fun y => √(∑ b, fderiv ℝ (fun y => F (t,y)) y (A.e t y b) ^ 2)
  have cs : Continuous s := (continuous_finsetSum _ fun b _ =>
    ((hs.continuous_fderiv (by simp)).clm_apply ((A.leaf t ht).smooth b).continuous).pow 2).sqrt
  have cf : Continuous fun y => ϑ 2 y * F (t,y) := (H.smooth 2).continuous.mul hs.continuous
  have h₄ (y : R₂) : ‖classicalGradient (fun y => ϑ 1 y * F (t,y)) y‖ ≤
      4*K * s y + 2 * graphConstant K Λ * ‖ϑ 2 y * F (t,y)‖ := by
    refine (gradient_smul_le ((H.smooth 1).differentiable (by simp) y)
      (hs.differentiable (by simp) y)).trans (add_le_add ?_ ?_)
    · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (label_gradient_le A hc hK ht _ y)
      rw [abs_of_nonneg (H.range 1 y).1]
      exact (H.range 1 y).2
    · by_cases hy : y ∈ tsupport (ϑ 1)
      · rw [H.nested 1 y hy,one_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (H.gradient_le (by norm_num) y) (norm_nonneg _)
      · have he : classicalGradient (ϑ 1) y = 0 := PiLp.ext fun i => by
          change fderiv ℝ (ϑ 1) y (axis i) = 0
          rw [fderiv_of_notMem_tsupport ℝ hy]
          rfl
        rw [he,norm_zero,mul_zero]
        positivity
  have h₅ : eLpNorm (fun y => 4*K * s y) 2 volume ≤
      ENNReal.ofReal (4*K) * ENNReal.ofReal r := by
    refine (eLpNorm_const_smul_le (c := 4*K) (f := s)).trans ?_
    rw [Real.enorm_of_nonneg (by positivity)]
    exact mul_le_mul_right (h₃ t ht) _
  have h₆ : eLpNorm (fun y => 2 * graphConstant K Λ * ‖ϑ 2 y * F (t,y)‖) 2 volume ≤
      ENNReal.ofReal (2 * graphConstant K Λ) * ENNReal.ofReal r := by
    refine (eLpNorm_const_smul_le (c := 2 * graphConstant K Λ)
      (f := fun y => ‖ϑ 2 y * F (t,y)‖)).trans ?_
    rw [Real.enorm_of_nonneg (by positivity),eLpNorm_norm]
    exact mul_le_mul_right (h₂ 2 (by norm_num) t ht) _
  refine (eLpNorm_mono_real h₄).trans ((eLpNorm_add_le
    (continuous_const.mul cs).aestronglyMeasurable
      (continuous_const.mul cf.norm).aestronglyMeasurable (by norm_num)).trans
        ((add_le_add h₅ h₆).trans_eq ?_))
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The blocks of `ϑ₁F`. -/
theorem cut_blocks : BlockBound C T (fun z => ϑ 1 z.2 * F z) (ENNReal.ofReal (bulkCost (1/2)) *
    ENNReal.ofReal ((1 + (4*K + 2 * graphConstant K Λ)) * r)) := by
  have hG := H.constant_nonneg
  have h (t : ℝ) (ht : t ∈ Icc 0 T) : ∃ h : MemLp (fun y => ϑ 1 y * F (t,y)) 2 volume,
      Sharp.Euclidean.realSize (1/2) (h.toLp _) ≤
        ENNReal.ofReal ((1 + (4*K + 2 * graphConstant K Λ)) * r) := by
    have hs : ContDiff ℝ 1 fun y => ϑ 1 y * F (t,y) :=
      ((H.smooth 1).mul (slice_smooth hF ht)).of_le (by exact_mod_cast le_top)
    have h₄ := h₂ 1 (by norm_num) t ht
    have h₅ := cut_slices A hc hK H hF hr h₂ h₃ ht
    refine ⟨⟨hs.continuous.aestronglyMeasurable,h₄.trans_lt ENNReal.ofReal_lt_top⟩,
      (half_classical hs _ ⟨(Sobolev.classicalGradient_continuous hs).aestronglyMeasurable,
        h₅.trans_lt ENNReal.ofReal_lt_top⟩).trans ((add_le_add h₄ h₅).trans_eq ?_)⟩
    rw [← ENNReal.ofReal_add hr (by positivity)]
    congr 1
    ring
  refine ⟨(ae_restrict_mem measurableSet_Icc).mono fun t ht => (h t ht).1,
    Bootstrap.Blocks.uniform C ((ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_)⟩
  obtain ⟨h₄,h₅⟩ := h t ht
  rwa [slice_eq h₄]

variable (h₄ : ∀ b, BlockBound C T (fun z => ϑ 0 z.2 *
  fderiv ℝ (fun y => F (z.1,y)) z.2 (A.e z.1 z.2 b)) (ENNReal.ofReal r))
include h₄

/-- Step 2: the blocks of the coordinate derivatives of `ϑ₀F`. -/
theorem cut_gradient_blocks : BlockBound C T (slabGradient fun z => ϑ 0 z.2 * F z)
    (ENNReal.ofReal (2 * (cost * (graphConstant K Λ +
      2 * graphConstant K Λ * √(graphConstant K Λ)) * (bulkCost (1/2) *
        (1 + (4*K + 2 * graphConstant K Λ))) + 2 * (cost * (cutEntryCost K Λ 1 * K))) * r)) := by
  have hG := H.constant_nonneg
  have hc₀ := cost_pos.le
  have hb₀ : 0 ≤ bulkCost (1/2) :=
    zero_le_one.trans (Massive.Arrays.one_le_bulkCost (by norm_num))
  have hn : 0 ≤ cutEntryCost K Λ 1 * K :=
    mul_nonneg (add_nonneg zero_le_one (entryCost_nonneg hK hG 1)) hK
  have h₅ := cut_blocks A hc hK H hF hr h₂ h₃ C
  have h₆ (a : Fin 2) := (h₅.mul (H.derivative_coefficient (T := T) (m := 0) (by norm_num) a)).add
    (BlockBound.sum Finset.univ fun b _ =>
      (h₄ b).mul (H.coordinate_coefficient A hc hK (m := 1) (by norm_num) a b))
  refine (BlockBound.of_entries (f := slabGradient fun z => ϑ 0 z.2 * F z) fun a =>
    (h₆ a).congr fun t ht y => ?_).mono (le_of_eq ?_)
  · have hs : ContDiff ℝ ∞ fun y => F (t,y) := slice_smooth hF ht
    change fderiv ℝ (fun y => ϑ 0 y * F (t,y)) y (axis a) = _
    rw [fderiv_fun_mul ((H.smooth 0).differentiable (by simp) y) (hs.differentiable (by simp) y)]
    simp only [add_apply,smul_apply,smul_eq_mul]
    rw [coordinate_derivative (A.e t y) (fderiv ℝ (fun y => F (t,y)) y) a,Finset.mul_sum,add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
    · by_cases hy : y ∈ tsupport (ϑ 0)
      · rw [H.nested 0 y hy]
        ring
      · rw [fderiv_of_notMem_tsupport ℝ hy]
        simp
    · linear_combination -((A.e t y).repr (axis a) b * fderiv ℝ (fun y => F (t,y)) y (A.e t y b)) *
        H.nested_mul 0 y
  · rw [Fintype.card_fin,Finset.card_univ,Fintype.card_fin]
    have h2 : ((2:ℕ):ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2,← ENNReal.ofReal_mul hc₀,← ENNReal.ofReal_mul hc₀,← ENNReal.ofReal_mul hb₀,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

/-- The supremum of `ϑ₀F` on the family. -/
theorem planar_endpoint {t : ℝ} (ht : t ∈ Icc 0 T) (y : R₂) :
    |ϑ 0 y * F (t,y)| ≤ endpointCost K Λ * r := by
  have hG := H.constant_nonneg
  have hc₀ := cost_pos.le
  have hk₀ := (kernelConstant_pos 1).le
  have hb₀ : 0 ≤ bulkCost (1/2) :=
    zero_le_one.trans (Massive.Arrays.one_le_bulkCost (by norm_num))
  have hn : 0 ≤ cutEntryCost K Λ 1 * K :=
    mul_nonneg (add_nonneg zero_le_one (entryCost_nonneg hK hG 1)) hK
  have hf : ContDiffOn ℝ ∞ (fun z : ℝ × R₂ => ϑ 0 z.2 * F z) (Icc 0 T ×ˢ univ) :=
    ((H.smooth 0).comp (contDiff_snd (E := ℝ) (F := R₂))).contDiffOn.mul hF
  have h₀ (z : ℝ × R₂) (hz : z.2 ∉ tsupport (ϑ 0)) : ϑ 0 z.2 * F z = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  have hO : IsCompact (tsupport (ϑ 0)) := H.compact 0
  have h₅ (t : ℝ) (ht : t ∈ Icc 0 T) :
      MemLp (fun y => slabGradient (fun z => ϑ 0 z.2 * F z) (t,y)) 2 volume := by
    obtain ⟨M,hM,h⟩ := PlanarTransport.slices_bounded A.time.1 hf hO h₀
    exact ⟨(Sobolev.classicalGradient_continuous ((slice_smooth hf ht).of_le
      (by exact_mod_cast le_top))).aestronglyMeasurable,(h t ht).2.trans_lt hM⟩
  have h₆ := (slice_blocks_le C A.time.1 (slabGradient_continuous A.time.1 hf) hO
    (fun z hz => PlanarTransport.slabGradient_outside hO h₀ hz) h₅ ht).trans
      (cut_gradient_blocks A hc hK H hF hr h₂ h₃ C h₄).blocks
  have hs : ContDiff ℝ 1 fun y => ϑ 0 y * F (t,y) :=
    (slice_smooth hf ht).of_le (by exact_mod_cast le_top)
  have h₇ := h₂ 0 (by norm_num) t ht
  have h₈ := slice_endpoint C hs ⟨hs.continuous.aestronglyMeasurable,
    h₇.trans_lt ENNReal.ofReal_lt_top⟩ (h₅ t ht) y
  have h₉ := h₈.trans (mul_le_mul_right (add_le_add h₇ h₆) _)
  rw [← ENNReal.ofReal_add hr (by positivity),← ENNReal.ofReal_mul hk₀,
    Real.enorm_eq_ofReal_abs,ENNReal.ofReal_le_ofReal_iff (by positivity)] at h₉
  refine h₉.trans (le_of_eq ?_)
  rw [endpointCost]
  ring

end Function

end Curvature.Optical.Alignment
