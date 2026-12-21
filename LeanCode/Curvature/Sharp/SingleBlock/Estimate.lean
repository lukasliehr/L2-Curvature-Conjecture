import Curvature.Sharp.SingleBlock.Cases
import Curvature.Sharp.Lists.Conjugate

/-!
# A single localized input at every time

The two cases of the integration by parts estimate give the same
scale ratio. At equal indices the operator contraction suffices.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.Sharp
open Sobolev (L2Class)

namespace SingleBlock

def rate (N k j : ℕ) :=
  ENNReal.ofReal (kernelConstant N ^ 2) * ENNReal.ofReal ((2:ℝ) ^ (-|(k:ℝ)-(j:ℝ)|))

theorem rate_symm (N j k : ℕ) : rate N j k = rate N k j := by
  rw [rate,rate,abs_sub_comm]

theorem rate_self (N j : ℕ) : 1 ≤ rate N j j := by
  have hh : 1 ≤ kernelConstant N := (one_le_scale N).trans (scale_le_kernelConstant N)
  simpa [rate] using ENNReal.ofReal_le_ofReal (one_le_pow₀ (n := 2) hh)

theorem rate_eq (N : ℕ) {j k : ℕ} (h : j ≤ k) :
    ENNReal.ofReal (scale k) * rate N k j =
      ENNReal.ofReal (kernelConstant N * scale j) * ENNReal.ofReal (kernelConstant N) := by
  have hK := (kernelConstant_pos N).le
  have hp := scale_pos k
  have hj := scale_pos j
  have he : (2:ℝ)^(-|(k:ℝ)-(j:ℝ)|) = scale j / scale k := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),neg_sub,
      Real.rpow_sub (by norm_num : (0:ℝ) < 2),Real.rpow_natCast,Real.rpow_natCast]
    rfl
  rw [rate,he,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_mul (mul_nonneg hK hj.le)]
  exact congrArg ENNReal.ofReal (by field_simp)

variable {T : ℝ} {N j k : ℕ} {u : SlabL2 T} {w : L2Class 2 ℂ} (a : Multiplier T)

theorem form_bound (h : k ≠ j) (hu : SlabLocalized T N j u) (hw : Localized N k w) (t : ℝ) :
    ‖form T t a.val u (fixed w)‖ₑ ≤ rate N k j * a.M * ‖u‖ₑ * ‖w‖ₑ := by
  rcases lt_or_gt_of_ne h with h|h
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (scale_pos j)).ne'
      ENNReal.ofReal_ne_top).mp
    rw [rate_symm N k j,← mul_assoc,← mul_assoc,← mul_assoc,rate_eq N h.le]
    exact slab_high a hu hw (by omega) t
  · apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (scale_pos k)).ne'
      ENNReal.ofReal_ne_top).mp
    rw [← mul_assoc,← mul_assoc,← mul_assoc,rate_eq N h.le]
    exact fixed_high a hu hw (by omega) t

theorem test (C : Cutoff) (hN : 1 ≤ N) (hu : SlabLocalized T N j u) (h : k ≠ j)
    (t : Icc 0 T) (z : L2Class 2 ℂ) :
    ‖⟪z,project C k (a.path u t)⟫_ℂ‖ₑ ≤ rate N k j * a.M * ‖u‖ₑ * ‖z‖ₑ := by
  rw [duality]
  refine (form_bound a h hu ((project_localized C k z).mono hN).star t.val).trans ?_
  rw [enorm_star_l2]
  exact mul_le_mul_right (enorm_le_iff_norm_le.mpr (norm_project_le C k z)) _

theorem test_self {y : L2Class 2 ℂ} {B : ℝ≥0∞}
    (h : ‖⟪y,y⟫_ℂ‖ₑ ≤ B * ‖y‖ₑ) : ‖y‖ₑ ≤ B := by
  by_cases hy : y = 0
  · simp [hy]
  have he : ‖⟪y,y⟫_ℂ‖ₑ = ‖y‖ₑ * ‖y‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg y),
      inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),sq]
  rw [he] at h
  exact (ENNReal.mul_le_mul_iff_left (enorm_ne_zero.mpr hy) enorm_ne_top).mp h

theorem pointwise (C : Cutoff) (hN : 1 ≤ N) (hu : SlabLocalized T N j u) (k : ℕ)
    (t : Icc 0 T) : ‖project C k (a.path u t)‖ₑ ≤ rate N k j * a.M * ‖u‖ₑ := by
  by_cases h : k = j
  · subst k
    refine (enorm_le_iff_norm_le.mpr (norm_project_le C j _)).trans
      ((enorm_le_iff_norm_le.mpr ((a.path u).norm_coe_le_norm t)).trans
      ((a.path_bound u).trans (mul_le_mul_left ?_ _)))
    exact le_add_self.trans (le_mul_of_one_le_left zero_le (rate_self N j))
  exact test_self (test a C hN hu h t _)

end SingleBlock

namespace Multiplier
variable {T : ℝ} {N j : ℕ} {u : SlabL2 T} (a : Multiplier T)

theorem block_pointwise (C : Cutoff) (hN : 1 ≤ N) (hu : SlabLocalized T N j u)
    (k : ℕ) (t : Icc 0 T) :
    ‖project C k (a.action u t)‖ₑ ≤ ENNReal.ofReal (kernelConstant N ^ 2) *
      ENNReal.ofReal ((2:ℝ)^(-|(k:ℝ)-(j:ℝ)|)) * a.M * ‖u‖ₑ :=
  SingleBlock.pointwise a C hN hu k t

theorem single_block (C : Cutoff) (hN : 1 ≤ N) (hu : SlabLocalized T N j u) (k : ℕ) :
    eLpNorm (fun t => project C k (primitiveLp (a.product_measurable u) (a.majorant_finite u) t))
      ⊤ (time T) ≤ ENNReal.ofReal (kernelConstant N ^ 2) *
        ENNReal.ofReal ((2:ℝ)^(-|(k:ℝ)-(j:ℝ)|)) * a.M * ‖u‖ₑ := by
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
  exact a.block_pointwise C hN hu k ⟨t,ht⟩

end Multiplier
end Curvature.Sharp
