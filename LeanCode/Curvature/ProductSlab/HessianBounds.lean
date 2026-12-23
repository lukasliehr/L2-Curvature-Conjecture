import Curvature.ProductSlab.Arrays
import Curvature.ProductSlab.Compact
import Curvature.ProductSlab.MeasureBounds
import Curvature.ProductSlab.SliceHessian

/-!
# Hessian and gradient comparisons on one slice

Lemma `st:fd156-1:hessian`. The arrays `(e_i(e_j f))` and `∇²f` differ by the rotations of the
frame acting on `df`, so the difference of the lengths is at most `|A||df|`. The tensor
inequality for the compactly supported covector `df` and Hölder with exponents `(3,6,2)` absorb
this error when `K b ≤ 1/2`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (arraySq spatialConnectionSq)
open Optical.NormalizedPhase.Interval
open Restart.Completed (length length₂ covariant)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

section Pointwise

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    (C : Connection.Setting I g t) (f : M → ℝ) (p : M)

/-- The rotations acting on the differential have length at most `|A||df|`. -/
theorem rotation_error : √(∑ z : Fin 3 × Fin 3, (∑ l, C.r z.1 p l z.2 * C.d f p l) ^ 2) ≤
    spatialLen C p * gradLen C f p := by
  have hv : 0 ≤ arraySq (C.d f p) := arraySq_nonneg _
  have hk : 0 ≤ C.normSqK p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ spatialConnectionSq C p := by
    rw [spatialConnectionSq_split]
    exact add_nonneg hk (Finset.sum_nonneg fun _ _ => upperSum_nonneg _)
  have hr (i : Fin 3) : (C.r i p).transpose = -C.r i p := rotation_skew C (C.e i.succ p)
  rw [spatialLen,gradLen,← Real.sqrt_mul hA]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun i _ => skew_action (hr i) (C.d f p)).trans ?_
  rw [← Finset.sum_mul,spatialConnectionSq_split]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk) hv

theorem second_length : secondLen C f p =
    √(∑ z : Fin 3 × Fin 3, C.d (fun q => C.d f q z.2) p z.1 ^ 2) := by
  rw [secondLen,Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem hessian_length : hessLen C f p =
    √(∑ z : Fin 3 × Fin 3, C.spatialHessian f z.1 z.2 p ^ 2) := by
  rw [hessLen,Fintype.sum_prod_type]

/-- The two second order lengths differ by at most `|A||df|`. -/
theorem second_le : secondLen C f p ≤ hessLen C f p + spatialLen C p * gradLen C f p := by
  rw [second_length,hessian_length]
  refine le_trans (le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun z _ => ?_)))
    ((length_add_le (fun z : Fin 3 × Fin 3 => C.spatialHessian f z.1 z.2 p)
      fun z => ∑ l, C.r z.1 p l z.2 * C.d f p l).trans
        (add_le_add_right (rotation_error C f p) _))
  rw [Connection.Setting.spatialHessian,sub_add_cancel]

theorem hessian_le : hessLen C f p ≤ secondLen C f p + spatialLen C p * gradLen C f p := by
  rw [second_length,hessian_length]
  refine le_trans (le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun z _ => ?_)))
    ((length_add_le (fun z : Fin 3 × Fin 3 => C.d (fun q => C.d f q z.2) p z.1)
      fun z => -1 * ∑ l, C.r z.1 p l z.2 * C.d f p l).trans (add_le_add_right ?_ _))
  · rw [Connection.Setting.spatialHessian,neg_one_mul,sub_eq_add_neg]
  · rw [length_smul,abs_neg,abs_one,one_mul]
    exact rotation_error C f p

end Pointwise

/-- Half of a finite quantity is absorbed. -/
theorem absorb_half {a b : ℝ≥0∞} (ha : a ≠ ⊤) (h : a ≤ b + 2⁻¹ * a) : a ≤ 2 * b := by
  have hf : 2⁻¹ * a ≠ ⊤ := ENNReal.mul_ne_top (by simp) ha
  have h₁ : 2⁻¹ * a + 2⁻¹ * a ≤ b + 2⁻¹ * a := by
    rwa [← add_mul,ENNReal.inv_two_add_inv_two,one_mul]
  exact (ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).mp
    (ENNReal.le_of_add_le_add_right hf h₁)

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S) {b K : ℝ}

/-- A continuous field with compact support on a slice has finite norms. -/
theorem compact_finite {V : Type*} [NormedAddCommGroup V] {F : Space → V} (hF : Continuous F)
    (hc : HasCompactSupport F) (p : ℝ≥0∞) (r : W.J) :
    eLpNorm F p (D.μ (D.time W r)) < ⊤ := by
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨C,hC,hb⟩ := D.slice_norm_bound W (F := fun q : W.J × Space => F q.2)
    (hF.comp continuous_snd) (R := R) (fun q hq => by
      by_contra h
      exact hq (hR q.2 (subset_tsupport F h))) p
  exact (hb r).trans_lt hC.lt_top

variable {D W} {f : W.J × Space → ℝ} (hf : SmoothScalar A f) {r : W.J}
    (hs : HasCompactSupport (fderiv ℝ fun x => f (r,x)))
include hf hs

theorem slice_d_support (i : Fin 3) : HasCompactSupport fun x => (D.setting W).d f (r,x) i := by
  refine hs.mono fun x hx h => hx ?_
  change (D.setting W).d f (r,x) i = 0
  rw [D.d_slice W hf,show fderiv ℝ (fun y => f (r,y)) x = 0 from h,zero_apply]

theorem slice_gradLen_support : HasCompactSupport fun x => gradLen (D.setting W) f (r,x) := by
  refine hs.mono fun x hx h => hx ?_
  change gradLen (D.setting W) f (r,x) = 0
  rw [gradLen,Real.sqrt_eq_zero (arraySq_nonneg _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [D.d_slice W hf,show fderiv ℝ (fun y => f (r,y)) x = 0 from h,zero_apply,sq,zero_mul]

theorem slice_second_support : HasCompactSupport fun x => secondLen (D.setting W) f (r,x) := by
  have h (j : Fin 3) := slice_gradLen_support (D := D) (smooth_d (D.setting W) hf j)
    ((slice_d_support (D := D) hf hs j).fderiv (𝕜 := ℝ))
  refine .intro (isCompact_iUnion fun j => h j) fun x hx => ?_
  have h₀ (j : Fin 3) : arraySq ((D.setting W).d (fun q => (D.setting W).d f q j) (r,x)) = 0 :=
    (Real.sqrt_eq_zero (arraySq_nonneg _)).mp (image_eq_zero_of_notMem_tsupport
      (f := fun x => gradLen (D.setting W) (fun q => (D.setting W).d f q j) (r,x))
      fun hj => hx (mem_iUnion.mpr ⟨j,hj⟩))
  rw [secondLen,Finset.sum_eq_zero fun j _ => h₀ j,Real.sqrt_zero]

theorem slice_hessian_support : HasCompactSupport fun x => hessLen (D.setting W) f (r,x) := by
  have h₁ := slice_second_support (D := D) hf hs
  have h₂ := slice_gradLen_support (D := D) hf hs
  refine .intro (h₁.isCompact.union h₂.isCompact) fun x hx => ?_
  have h := hessian_le (D.setting W) f (r,x)
  rw [image_eq_zero_of_notMem_tsupport (f := fun x => secondLen (D.setting W) f (r,x))
      fun h => hx (.inl h),
    image_eq_zero_of_notMem_tsupport (f := fun x => gradLen (D.setting W) f (r,x))
      fun h => hx (.inr h),mul_zero,add_zero] at h
  exact h.antisymm (hessLen_nonneg _ _ _)

theorem slice_second_finite : D.norm W 2 (hessLen (D.setting W) f) r < ⊤ ∧
    D.norm W 2 (secondLen (D.setting W) f) r < ⊤ ∧
    ∀ p, D.norm W p (gradLen (D.setting W) f) r < ⊤ :=
  have hr : Continuous fun x : Space => (r,x) := continuous_const.prodMk continuous_id
  ⟨D.compact_finite W ((hessLen_continuous _ hf).comp hr) (slice_hessian_support hf hs) _ _,
    D.compact_finite W ((secondLen_continuous _ hf).comp hr) (slice_second_support hf hs) _ _,
    fun _ => D.compact_finite W ((gradLen_continuous _ hf).comp hr)
      (slice_gradLen_support hf hs) _ _⟩

variable (hS : D.Sobolev W K)
include hS

/-- The tensor inequality for the differential. -/
theorem Sobolev.gradient_hessian : D.norm W 6 (gradLen (D.setting W) f) r ≤
    ENNReal.ofReal K * D.norm W 2 (hessLen (D.setting W) f) r := by
  have h := hS.covector r (fderiv ℝ fun x => f (r,x))
    ((slice_contDiff hf r).fderiv_right (m := ∞) (by simp)) hs
  simp only [← D.gradLen_slice W hf,← D.hessLen_slice W hf] at h
  exact h

/-- The scalar inequality for the frame derivatives. -/
theorem Sobolev.gradient_second : D.norm W 6 (gradLen (D.setting W) f) r ≤
    ENNReal.ofReal K * D.norm W 2 (secondLen (D.setting W) f) r := by
  have hr : Continuous fun x : Space => (r,x) := continuous_const.prodMk continuous_id
  have hd (i : Fin 3) := smooth_d (D.setting W) hf i
  have h₁ (i : Fin 3) : eLpNorm (fun x => (D.setting W).d f (r,x) i) 6 (D.μ (D.time W r)) ≤
      ENNReal.ofReal K * eLpNorm (fun x => gradLen (D.setting W)
        (fun q => (D.setting W).d f q i) (r,x)) 2 (D.μ (D.time W r)) := by
    have h := hS.scalar r (fun x => (D.setting W).d f (r,x) i) (slice_contDiff (hd i) r)
      (slice_d_support hf hs i)
    simpa only [D.gradLen_slice W (hd i)] using h
  have h₂ := array_square (μ := D.μ (D.time W r)) (u := fun i x => (D.setting W).d f (r,x) i)
    (fun i => ((scalar_continuous (hd i)).comp hr).aestronglyMeasurable) (q := 3) (by norm_num)
  have h₃ := array_two (μ := D.μ (D.time W r)) (u := fun i x => gradLen (D.setting W)
    (fun q => (D.setting W).d f q i) (r,x))
    fun i => ((gradLen_continuous _ (hd i)).comp hr).aestronglyMeasurable
  rw [show (3:ℝ≥0∞) * 2 = 6 by norm_num] at h₂
  refine (ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero).mp (h₂.trans ?_)
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left' (h₁ i) 2).trans ?_
  simp only [mul_pow]
  rw [← Finset.mul_sum,← h₃]
  refine le_of_eq (congrArg (fun a => ENNReal.ofReal K ^ 2 * a ^ 2) ?_)
  refine congrArg (fun F => eLpNorm F 2 (D.μ (D.time W r))) (funext fun x => ?_)
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [gradLen,Real.sq_sqrt (arraySq_nonneg _)]

variable (hc : D.Coefficients W b) (hb : K * b ≤ 1/2)
include hc hb

/-- **Lemma** `st:fd156-1:hessian` for the restriction of a smooth function on the product. -/
theorem hessian_bounds :
    D.norm W 2 (hessLen (D.setting W) f) r ≤ 2 * D.norm W 2 (secondLen (D.setting W) f) r ∧
    D.norm W 2 (secondLen (D.setting W) f) r ≤ 2 * D.norm W 2 (hessLen (D.setting W) f) r ∧
    D.norm W 6 (gradLen (D.setting W) f) r ≤
      ENNReal.ofReal K * D.norm W 2 (hessLen (D.setting W) f) r ∧
    D.norm W 6 (gradLen (D.setting W) f) r ≤
      ENNReal.ofReal K * D.norm W 2 (secondLen (D.setting W) f) r := by
  have hr : Continuous fun x : Space => (r,x) := continuous_const.prodMk continuous_id
  have c₁ := (spatialLen_continuous (D.setting W)).comp hr
  have c₂ := (gradLen_continuous (D.setting W) hf).comp hr
  have c₃ := (hessLen_continuous (D.setting W) hf).comp hr
  have c₄ := (secondLen_continuous (D.setting W) hf).comp hr
  have h₁ := hS.gradient_hessian hf hs
  have he : eLpNorm (fun x => spatialLen (D.setting W) (r,x) * gradLen (D.setting W) f (r,x)) 2
      (D.μ (D.time W r)) ≤ 2⁻¹ * D.norm W 2 (hessLen (D.setting W) f) r := by
    refine (Background.holder (v := 3) (w := 6) ?_ c₁.aestronglyMeasurable
      c₂.aestronglyMeasurable).trans ?_
    · rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
      norm_num [ENNReal.toReal_add]
    refine (mul_le_mul' (hc.slices.1 r).2.1 h₁).trans ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul hc.nonneg,mul_comm b]
    refine mul_le_mul_left ((ENNReal.ofReal_le_ofReal hb).trans_eq ?_) _
    rw [one_div,ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]
  have hA {u v w : W.J × Space → ℝ} (hv : Continuous fun x => v (r,x))
      (hw : Continuous fun x => w (r,x)) (h₀ : ∀ x, 0 ≤ u (r,x))
      (h : ∀ x, u (r,x) ≤ v (r,x) + w (r,x)) :
      D.norm W 2 u r ≤ D.norm W 2 v r + D.norm W 2 w r := by
    refine (eLpNorm_mono_real fun x => ?_).trans
      (eLpNorm_add_le hv.aestronglyMeasurable hw.aestronglyMeasurable one_le_two)
    rw [Real.norm_of_nonneg (h₀ x)]
    exact h x
  have h₂ := hA (u := hessLen (D.setting W) f) (v := secondLen (D.setting W) f)
    (w := fun q => spatialLen (D.setting W) q * gradLen (D.setting W) f q) c₄ (c₁.mul c₂)
    (fun x => hessLen_nonneg _ _ _) fun x => hessian_le _ _ _
  have h₃ := hA (u := secondLen (D.setting W) f) (v := hessLen (D.setting W) f)
    (w := fun q => spatialLen (D.setting W) q * gradLen (D.setting W) f q) c₃ (c₁.mul c₂)
    (fun x => secondLen_nonneg _ _ _) fun x => second_le _ _ _
  refine ⟨absorb_half (slice_second_finite hf hs).1.ne (h₂.trans (add_le_add_right he _)),?_,h₁,
    hS.gradient_second hf hs⟩
  refine (h₃.trans (add_le_add_right he _)).trans ?_
  rw [two_mul]
  exact add_le_add_right (mul_le_of_le_one_left' (by simp)) _

omit hf hs hS hc hb in
/-- The same comparisons for a smooth function on `Σ_t` whose differential has compact support. The
frame derivatives are the ones of its extension independent of time, which depend only on the
function on the slice. -/
theorem slice_hessian (hS : D.Sobolev W K) (hc : D.Coefficients W b) (hb : K * b ≤ 1/2)
    (r : W.J) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport (fderiv ℝ f)) :
    D.norm W 2 (hessLen (D.setting W) fun q => f q.2) r ≤
      2 * D.norm W 2 (secondLen (D.setting W) fun q => f q.2) r ∧
    D.norm W 2 (secondLen (D.setting W) fun q => f q.2) r ≤
      2 * D.norm W 2 (hessLen (D.setting W) fun q => f q.2) r ∧
    D.norm W 6 (gradLen (D.setting W) fun q => f q.2) r ≤
      ENNReal.ofReal K * D.norm W 2 (hessLen (D.setting W) fun q => f q.2) r ∧
    D.norm W 6 (gradLen (D.setting W) fun q => f q.2) r ≤
      ENNReal.ofReal K * D.norm W 2 (secondLen (D.setting W) fun q => f q.2) r :=
  hessian_bounds (slice_constant hf) hs hS hc hb

end Framed

/-- The differential of a test has compact support on each slice. -/
theorem test_slice {J : Time.Domain} {f : J × Space → ℝ} (hf : Atoms.Test A f) (r : J) :
    HasCompactSupport (fderiv ℝ fun x => f (r,x)) := by
  refine .intro (hf.compact.image continuous_snd) fun x hx => ?_
  have h : mvfderiv A f (r,x) = 0 := Atoms.derivative_zero fun h => hx ⟨(r,x),h,rfl⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have hd := slice_scalar_deriv hf.smooth r x v
  have he : mvfderiv S₃ (fun y : Space => f (slice r y)) x = fderiv ℝ (fun y => f (r,y)) x :=
    mfderiv_eq_fderiv
  rw [he] at hd
  exact hd.trans (congrArg (fun L : TangentSpace A (r,x) →L[ℝ] ℝ => L _) h)

end Curvature.ProductSlab
