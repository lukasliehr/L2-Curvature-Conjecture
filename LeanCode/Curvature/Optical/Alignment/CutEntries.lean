import Curvature.Optical.Alignment.Face
import Curvature.Optical.FixedFace.Traces.Planar
import Curvature.Optical.Massive.Multiplier
import Curvature.Sharp.Frame.Spatial.Components

/-!
# Cutoff components on a leaf and the list multiplier

The two estimates behind Lemma `st:fd115-3:multipliers`, on a single leaf. In an orthonormal frame
the derivative of the components of `ϑB` is the sum of the derivative of the cutoff, the components
of `ϑ∇̸B` and the terms with the frame derivative. The last ones are bounded by Hölder's inequality
on the support. The multiplier acts block by block, and the off-diagonal decay is summed after the
essential supremum in time.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Fourier.ProductL2 (slice coe_slice)
open Massive (half_column)
open Massive.Multiplier (cost decay column_cost blocks_real)
open Planar.Bands (realFourier fixedRealFourier)
open Sharp (Cutoff kernelConstant realProject)
open Sharp.Frame (Basis₂ Leaf ListSpace Regular components components_apply spatialGradient
  spatial_insert words)
open Sobolev (L2Class axis classicalGradient)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-! ### The components on a leaf -/

section Rows
variable {K : ℝ} {p q : ℕ}

/-- The square sum of the components splits over the first covariant slot. -/
theorem rows_square (e : Basis₂) (W : Tensor R₂ p (q+1)) : ‖components e p (q+1) W‖ ^ 2 =
    ∑ a, ‖components e p q (Tensor.insert 0 (e a) W)‖ ^ 2 := by
  have h₁ (a : Fin 2) : ‖components e p q (Tensor.insert 0 (e a) W)‖ ^ 2 =
      ∑ I : Fin p → Fin 2, ∑ J : Fin q → Fin 2,
        Tensor.components e p (q+1) W (I,Fin.cons a J) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,← (words p q).sum_comp,Fintype.sum_prod_type]
    simp only [components_apply,Equiv.symm_apply_apply,Tensor.insert_basis]
  have h₂ : ‖components e p (q+1) W‖ ^ 2 = ∑ I : Fin p → Fin 2, ∑ a : Fin 2,
      ∑ J : Fin q → Fin 2, Tensor.components e p (q+1) W (I,Fin.cons a J) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,← (words p (q+1)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin (q+1) => Fin 2).sum_comp,Fintype.sum_prod_type]
    simp only [components_apply,Equiv.symm_apply_apply]
    rfl
  rw [h₂,Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => (h₁ a).symm

variable (L : Leaf K) {F : R₂ → Tensor R₂ p q} (hF : Regular F) (x : R₂)
include hF

/-- The covariant derivative in the directions of the frame. -/
theorem derivative_rows : ‖L.list (spatialGradient L.P F) x‖ ^ 2 =
    ∑ a, ‖L.derivative (L.list F) x (L.e x a)‖ ^ 2 :=
  (rows_square (L.e x) _).trans (Finset.sum_congr rfl fun a _ => by
    rw [spatial_insert,L.spatial_apply hF])

theorem derivative_le (v : R₂) : ‖L.derivative (L.list F) x v‖ ≤
    √(L.P.g x v v) * ‖L.list (spatialGradient L.P F) x‖ := by
  have h₁ : L.derivative (L.list F) x v =
      ∑ a, (L.e x).repr v a • L.derivative (L.list F) x (L.e x a) := by
    conv_lhs => rw [← (L.e x).sum_repr v,map_sum]
    simp only [map_smul]
  have h₂ : ∑ a, |(L.e x).repr v a| ^ 2 = L.P.g x v v := by
    conv_rhs => rw [← (L.e x).sum_repr v]
    simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,L.ortho]
    simp only [Fin.sum_univ_two,sq_abs]
    norm_num
    ring
  rw [← h₂,← Real.sqrt_sq (norm_nonneg (L.list (spatialGradient L.P F) x)),
    derivative_rows L hF x,h₁]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit x in
theorem rows_continuous : Continuous fun x => ‖L.list (spatialGradient L.P F) x‖ := by
  have h (x : R₂) : ‖L.list (spatialGradient L.P F) x‖ =
      √(∑ a, ‖L.derivative (L.list F) x (L.e x a)‖ ^ 2) := by
    rw [← derivative_rows L hF x,Real.sqrt_sq (norm_nonneg _)]
  simp only [h]
  refine (continuous_finsetSum _ fun a _ => (Continuous.norm ?_).pow 2).sqrt
  exact ((contDiffOn_univ.mp (L.derivative_smooth isOpen_univ
    (contDiffOn_univ.mpr ((L.smooth_iff F).mp hF)))).clm_apply (L.smooth a)).continuous

/-- The three terms in the derivative of the cutoff components. -/
theorem cut_derivative_le {ϑ : R₂ → ℝ} (hϑ : Differentiable ℝ ϑ) (i : Fin 2) :
    ‖fderiv ℝ (fun y => ϑ y • L.list F y) x (axis i)‖ ≤ ‖fderiv ℝ ϑ x‖ * ‖L.list F x‖ +
      |ϑ x| * (√K * ‖L.list (spatialGradient L.P F) x‖ +
        (p+q:ℕ) * (√K * L.length x) * ‖L.list F x‖) := by
  have hd : DifferentiableAt ℝ (L.list F) x :=
    ((L.smooth_iff F).mp hF).differentiable (by simp) x
  have h₁ : fderiv ℝ (L.list F) x (axis i) = L.derivative (L.list F) x (axis i) +
      L.correction x (axis i) (L.list F x) := by
    rw [L.derivative_apply,sub_add_cancel]
  have hu := (L.P.bounds x (axis i)).2
  rw [Sobolev.norm_axis,one_pow,mul_one] at hu
  have h₂ : ‖fderiv ℝ (L.list F) x (axis i)‖ ≤ √K * ‖L.list (spatialGradient L.P F) x‖ +
      (p+q:ℕ) * (√K * L.length x) * ‖L.list F x‖ := by
    rw [h₁]
    exact (norm_add_le _ _).trans (add_le_add ((derivative_le L hF x (axis i)).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hu) (norm_nonneg _)))
        (L.correction_bound x i _))
  rw [fderiv_fun_smul (hϑ x) hd,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    add_comm (ϑ x • _)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa only [Sobolev.norm_axis,mul_one] using (fderiv ℝ ϑ x).le_opNorm (axis i)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)

end Rows

/-- The cost of the derivative of the components of rank r for a cutoff with constant c. -/
def entryCost (K c : ℝ) (r : ℕ) : ℝ := 2 * (c * √c + √K + r * √K * (K * c ^ (1/4:ℝ)))

theorem entryCost_nonneg {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (r : ℕ) : 0 ≤ entryCost K c r := by
  unfold entryCost
  positivity

/-- The gradient of the cutoff components in `L²(dy)`. The frame terms use Hölder's inequality on
the support of the cutoff. -/
theorem cut_gradient_bound {K : ℝ} {p q : ℕ} (L : Leaf K) {F : R₂ → Tensor R₂ p q}
    (hF : Regular F) {ϑ : R₂ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ) {c M₀ M₁ : ℝ} (hc : 0 ≤ c)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (h₁ : ∀ y, |ϑ y| ≤ 1) (h₂ : ∀ y, ‖fderiv ℝ ϑ y‖ ≤ c)
    (h₃ : volume (tsupport ϑ) ≤ ENNReal.ofReal c) (hB : ∀ y, ‖L.list F y‖ ≤ M₀)
    (hG : eLpNorm (L.list (spatialGradient L.P F)) 2 volume ≤ ENNReal.ofReal M₁) :
    eLpNorm (classicalGradient fun y => ϑ y • L.list F y) 2 volume ≤
      ENNReal.ofReal (entryCost K c (p+q) * (M₀+M₁)) := by
  have hK : 0 ≤ K := L.P.pos.le
  let O := tsupport ϑ
  have hO : MeasurableSet O := (isClosed_tsupport ϑ).measurableSet
  let g₁ : R₂ → ℝ := O.indicator fun _ => c * M₀
  let g₂ : R₂ → ℝ := fun y => √K * ‖L.list (spatialGradient L.P F) y‖
  let g₃ : R₂ → ℝ := fun y => (p+q:ℕ) * √K * M₀ * O.indicator L.length y
  have hp (y : R₂) : ‖classicalGradient (fun y => ϑ y • L.list F y) y‖ ≤
      2 * (g₁ y + g₂ y + g₃ y) := by
    have h₀ : 0 ≤ g₁ y + g₂ y + g₃ y := by
      refine add_nonneg (add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
        (by positivity)) (mul_nonneg (by positivity)
          (indicator_nonneg (fun _ _ => L.length_nonneg _) _))
    have hi (i : Fin 2) : ‖fderiv ℝ (fun y => ϑ y • L.list F y) y (axis i)‖ ≤
        g₁ y + g₂ y + g₃ y := by
      by_cases hy : y ∈ O
      · refine (cut_derivative_le L hF y (hϑ.differentiable (by simp)) i).trans ?_
        have h₄ := mul_le_mul (h₂ y) (hB y) (norm_nonneg _) hc
        have h₅ : (p+q:ℕ) * (√K * L.length y) * ‖L.list F y‖ ≤ (p+q:ℕ) * √K * M₀ * L.length y := by
          have := mul_le_mul_of_nonneg_left (hB y)
            (show 0 ≤ (p+q:ℕ) * (√K * L.length y) from
              mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (L.length_nonneg _)))
          linarith
        have h₆ : 0 ≤ √K * ‖L.list (spatialGradient L.P F) y‖ +
            (p+q:ℕ) * (√K * L.length y) * ‖L.list F y‖ :=
          add_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (L.length_nonneg _))) (norm_nonneg _))
        have h₇ := mul_le_of_le_one_left h₆ (h₁ y)
        simp only [g₁,g₂,g₃,indicator_of_mem hy]
        linarith
      · have h₄ : (fun y => ϑ y • L.list F y) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport ϑ).isOpen_compl.mem_nhds hy] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
        rw [h₄.fderiv_eq,fderiv_const_apply,zero_apply,norm_zero]
        exact h₀
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Sobolev.gradient_norm_sq,Fin.sum_univ_two]
    have h₄ := pow_le_pow_left₀ (norm_nonneg _) (hi 0) 2
    have h₅ := pow_le_pow_left₀ (norm_nonneg _) (hi 1) 2
    change ‖fderiv ℝ (fun y => ϑ y • L.list F y) y (axis 0)‖ ^ 2 +
      ‖fderiv ℝ (fun y => ϑ y • L.list F y) y (axis 1)‖ ^ 2 ≤ _
    nlinarith [sq_nonneg (g₁ y + g₂ y + g₃ y)]
  have hg₁ : AEStronglyMeasurable g₁ volume :=
    aestronglyMeasurable_const.indicator hO
  have hg₂ : AEStronglyMeasurable g₂ volume :=
    ((rows_continuous L hF).const_mul _).aestronglyMeasurable
  have hg₃ : AEStronglyMeasurable g₃ volume :=
    (L.length_continuous.aestronglyMeasurable.indicator hO).const_mul _
  have e₁ : eLpNorm g₁ 2 volume ≤ ENNReal.ofReal (c * M₀ * √c) := by
    rw [eLpNorm_indicator_const hO (by norm_num) (by norm_num),
      Real.enorm_of_nonneg (r := c * M₀) (by positivity),
      ENNReal.ofReal_mul (p := c * M₀) (by positivity)]
    refine mul_le_mul_right ((ENNReal.rpow_le_rpow h₃ (by norm_num)).trans_eq ?_) _
    rw [ENNReal.ofReal_rpow_of_nonneg hc (by norm_num),Real.sqrt_eq_rpow]
    norm_num
  have e₂ : eLpNorm g₂ 2 volume ≤ ENNReal.ofReal (√K * M₁) := by
    refine (eLpNorm_const_smul_le (c := √K)
      (f := fun y => ‖L.list (spatialGradient L.P F) y‖)).trans ?_
    rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _),eLpNorm_norm,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact mul_le_mul_right hG _
  have e₃ : eLpNorm g₃ 2 volume ≤
      ENNReal.ofReal ((p+q:ℕ) * √K * M₀ * (K * c ^ (1/4:ℝ))) := by
    refine (eLpNorm_const_smul_le (c := (p+q:ℕ) * √K * M₀) (f := O.indicator L.length)).trans ?_
    rw [Real.enorm_of_nonneg (by positivity),
      ENNReal.ofReal_mul (p := (p+q:ℕ) * √K * M₀) (by positivity)]
    refine mul_le_mul_right ?_ _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hO,ENNReal.ofReal_mul hK]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 4) (by norm_num)
      L.length_continuous.aestronglyMeasurable).trans (mul_le_mul'
        ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans L.bound) ?_)
    rw [Measure.restrict_apply_univ,← ENNReal.ofReal_rpow_of_nonneg hc (by norm_num)]
    refine (ENNReal.rpow_le_rpow h₃ (by norm_num)).trans_eq ?_
    norm_num
  refine (eLpNorm_mono_real hp).trans ((eLpNorm_const_smul_le (c := (2:ℝ))
    (f := fun y => g₁ y + g₂ y + g₃ y)).trans ?_)
  have e₄ : eLpNorm (fun y => g₁ y + g₂ y + g₃ y) 2 volume ≤ ENNReal.ofReal
      (c * M₀ * √c + √K * M₁ + (p+q:ℕ) * √K * M₀ * (K * c ^ (1/4:ℝ))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_add_le (hg₁.add hg₂) hg₃ (by norm_num)).trans
      (add_le_add ((eLpNorm_add_le hg₁ hg₂ (by norm_num)).trans (add_le_add e₁ e₂)) e₃)
  rw [Real.enorm_of_nonneg (by norm_num)]
  refine (mul_le_mul_right e₄ _).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₄ : 0 ≤ c * √c := by positivity
  have h₅ : 0 ≤ (p+q:ℕ) * √K * (K * c ^ (1/4:ℝ)) := by positivity
  have h₆ := Real.sqrt_nonneg K
  unfold entryCost
  nlinarith [mul_nonneg h₄ hM₁,mul_nonneg h₅ hM₁,mul_nonneg h₆ hM₀]

/-! ### The list multiplier -/

section Multiplier
variable (C : Cutoff) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : ℝ}

/-- The two norms of a multiplier on a slice. -/
theorem multiplier_mem {b : R₂ → ℝ} (hb : ContDiff ℝ 1 b)
    (hM : eLpNorm b ⊤ volume + eLpNorm (classicalGradient b) 2 volume ≤ ENNReal.ofReal M) :
    MemLp b ⊤ volume ∧ MemLp (classicalGradient b) 2 volume :=
  ⟨⟨hb.continuous.aestronglyMeasurable,(le_self_add.trans hM).trans_lt ENNReal.ofReal_lt_top⟩,
    ⟨(Sobolev.classicalGradient_continuous hb).aestronglyMeasurable,
      (le_add_self.trans hM).trans_lt ENNReal.ofReal_lt_top⟩⟩

omit [FiniteDimensional ℝ E] in
theorem multiply_mem {b : R₂ → ℝ} (hb : MemLp b ⊤ volume) {h : R₂ → E} (hh : MemLp h 2 volume) :
    MemLp (fun y => b y • h y) 2 volume := hh.smul hb

/-- The multiplier estimate on a single slice. The constant does not depend on the list. -/
theorem fixed_multiply {b : R₂ → ℝ} (hb : ContDiff ℝ 1 b)
    (hM : eLpNorm b ⊤ volume + eLpNorm (classicalGradient b) 2 volume ≤ ENNReal.ofReal M)
    {u v : L2Class 2 E} (he : ⇑v =ᵐ[volume] fun y => b y • u y) :
    fixedRealFourier C v ≤ ENNReal.ofReal cost * ENNReal.ofReal M * fixedRealFourier C u := by
  obtain ⟨h₁,h₂⟩ := multiplier_mem hb hM
  have h₃ (k : ℕ) := blocks_real C h₁ h₂ (FixedFace.Traces.classical_weak hb) he k
  refine (ENNReal.tsum_le_tsum h₃).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right]
  refine (mul_le_mul' (mul_le_mul_right hM _) (ENNReal.tsum_le_tsum fun j =>
    mul_le_mul_left (half_column j) _)).trans ?_
  rw [ENNReal.tsum_mul_left,← mul_assoc,fixedRealFourier]
  refine mul_le_mul_left ?_ _
  rw [mul_right_comm,← ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal column_cost) _

/-- The multiplier estimate for the norm `𝒳_∞` on a slab. -/
theorem blocks_multiply {S : ℝ} {b : ℝ × R₂ → ℝ} (hb : ∀ t ∈ Icc 0 S, ContDiff ℝ 1 fun y => b (t,y))
    (hM : ∀ t ∈ Icc 0 S, eLpNorm (fun y => b (t,y)) ⊤ volume +
      eLpNorm (classicalGradient fun y => b (t,y)) 2 volume ≤ ENNReal.ofReal M)
    {h : ℝ × R₂ → E} (hh : ∀ᵐ t ∂Sharp.time S, MemLp (fun y => h (t,y)) 2 volume) :
    realFourier C ⊤ S (fun z => b z • h z) ≤
      ENNReal.ofReal cost * ENNReal.ofReal M * realFourier C ⊤ S h := by
  let A (j : ℕ) := eLpNorm (fun t => realProject C j (slice volume h t)) ⊤ (Sharp.time S)
  have h₁ : ∀ᵐ t ∂Sharp.time S, ∀ j, ‖realProject C j (slice volume h t)‖ₑ ≤ A j :=
    ae_all_iff.mpr fun j => by
      simp only [A,eLpNorm_exponent_top]
      exact ae_le_eLpNormEssSup
  have h₃ (k : ℕ) : eLpNorm (fun t => realProject C k (slice volume (fun z => b z • h z) t)) ⊤
      (Sharp.time S) ≤ ENNReal.ofReal (kernelConstant 1 ^ 2) * ENNReal.ofReal M *
        ∑' j, decay k j * A j := by
    rw [eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [h₁,hh,ae_restrict_mem measurableSet_Icc] with t ht hu hS
    obtain ⟨h₄,h₅⟩ := multiplier_mem (hb t hS) (hM t hS)
    have he : ⇑(slice volume (fun z => b z • h z) t) =ᵐ[volume]
        fun y => b (t,y) • slice volume h t y :=
      (coe_slice (multiply_mem h₄ hu)).trans ((coe_slice hu).mono fun y hy =>
        congrArg (b (t,y) • ·) hy.symm)
    exact (blocks_real C h₄ h₅ (FixedFace.Traces.classical_weak (hb t hS)) he k).trans
      (mul_le_mul' (mul_le_mul_right (hM t hS) _)
        (ENNReal.tsum_le_tsum fun j => mul_le_mul_right (ht j) _))
  refine (ENNReal.tsum_le_tsum h₃).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_right]
  refine (mul_le_mul_right (ENNReal.tsum_le_tsum fun j =>
    mul_le_mul_left (half_column j) _) _).trans ?_
  rw [ENNReal.tsum_mul_left,← mul_assoc]
  refine mul_le_mul_left ?_ _
  rw [mul_right_comm,← ENNReal.ofReal_mul (sq_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal column_cost) _

end Multiplier
end Curvature.Optical.Alignment
