import Curvature.Extension.Classical.Arrays
import Curvature.Weighted.Identification

/-!
# Comparing the two spatial weights

Definition 42.1, `st:classical-extension:notation` (part08.tex, lines 70–180).
Each comparison uses the exact exponent at the indicated multi-index.
Thus the constants are fixed before the choice of the function.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

def p (x : X) := 1 + ‖x‖

theorem p_pos (x : X) : 0 < p x := by unfold p; positivity

theorem p_continuous : Continuous p := continuous_const.add continuous_norm

theorem weight_comparison (x : X) :
    weight x ≤ p x ∧ p x ≤ Real.sqrt 2 * weight x := by
  have hp := p_pos x
  have hw : weight x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have he : p x = 1 + ‖x‖ := rfl
  constructor
  · exact le_of_sq_le_sq (by nlinarith [norm_nonneg x]) hp.le
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (weight_pos x).le)
    rw [mul_pow, hw, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (‖x‖ - 1)]

theorem powers_comparison (x : X) (a : ℝ) :
    2 ^ (-|a| / 2) * weight x ^ a ≤ p x ^ a ∧
      p x ^ a ≤ 2 ^ (|a| / 2) * weight x ^ a := by
  have hw := weight_pos x
  have hr : 1 ≤ p x / weight x := (one_le_div hw).mpr (weight_comparison x).1
  have hs : p x / weight x ≤ Real.sqrt 2 := (div_le_iff₀ hw).mpr (weight_comparison x).2
  have h₀ : 0 < p x / weight x := zero_lt_one.trans_le hr
  have he (z : ℝ) : Real.sqrt 2 ^ z = 2 ^ (z / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hu := (Real.rpow_le_rpow_of_exponent_le hr (le_abs_self a)).trans
    (Real.rpow_le_rpow h₀.le hs (abs_nonneg a))
  have hl := (Real.rpow_le_rpow_of_nonpos h₀ hs (neg_nonpos.mpr (abs_nonneg a))).trans
    (Real.rpow_le_rpow_of_exponent_le hr (neg_abs_le a))
  rw [he, Real.div_rpow (p_pos x).le hw.le] at hl hu
  exact ⟨(le_div_iff₀ (Real.rpow_pos_of_pos hw _)).mp hl,
    (div_le_iff₀ (Real.rpow_pos_of_pos hw _)).mp hu⟩

def multiplier (ν : ℝ) (α : Weighted.Index) (x : X) : ℝ := p x ^ exponent ν α

theorem multiplier_pos (ν : ℝ) (α : Weighted.Index) (x : X) : 0 < multiplier ν α x :=
  Real.rpow_pos_of_pos (p_pos x) _

theorem continuous_multiplier (ν : ℝ) (α : Weighted.Index) : Continuous (multiplier ν α) :=
  p_continuous.rpow_const (fun x => Or.inl (p_pos x).ne')

@[simp] theorem multiplier_A (x : X) : multiplier (-1/2) 0 x = (p x)⁻¹ := by
  rw [multiplier, show exponent (-1/2) 0 = -1 by norm_num [exponent], Real.rpow_neg_one]

@[simp] theorem multiplier_T (x : X) : multiplier (-3/2) 0 x = 1 := by
  rw [multiplier, show exponent (-3/2) 0 = 0 by norm_num [exponent], Real.rpow_zero]

@[simp] theorem multiplier_Z (x : X) : multiplier (-5/2) 0 x = p x := by
  rw [multiplier, show exponent (-5/2) 0 = 1 by norm_num [exponent], Real.rpow_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Region} {s : ℕ} {ν : ℝ} {f : X → E}

def term (U : Region) (ν : ℝ) (α : Weighted.Index) (f : X → E) (x : X) :=
  multiplier ν α x • derivative U α f x

def termNorm (U : Region) (ν : ℝ) (α : Weighted.Index) (f : X → E) : ℝ≥0∞ :=
  eLpNorm (term U ν α f) 2 (vol U)

def multiSq (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) : ℝ≥0∞ :=
  ∑ α : JetIndex s, termNorm U ν α.val f ^ 2

def multiNorm (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) : ℝ≥0∞ :=
  multiSq U s ν f ^ (1 / 2 : ℝ)

def sumNorm (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) : ℝ≥0∞ :=
  ∑ α : JetIndex s, termNorm U ν α.val f

def Mem (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) : Prop :=
  LocalSobolev U s f ∧ multiNorm U s ν f < ⊤

theorem multiNorm_sq (U : Region) (s : ℕ) (ν : ℝ) (f : X → E) :
    multiNorm U s ν f ^ 2 = multiSq U s ν f := by
  rw [multiNorm, one_div, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]

theorem multiNorm_finite_iff :
    multiNorm U s ν f < ⊤ ↔ ∀ α : JetIndex s, termNorm U ν α.val f < ⊤ := by
  rw [multiNorm, ENNReal.rpow_lt_top_iff_of_pos (by positivity), multiSq, ENNReal.sum_lt_top]
  simp [ENNReal.pow_lt_top_iff]

theorem term_comparison (U : Region) (ν : ℝ) (α : Weighted.Index) (f : X → E) :
    ENNReal.ofReal (2 ^ (-|exponent ν α| / 2)) *
        eLpNorm (weightedPartial U ν α f) 2 (vol U) ≤ termNorm U ν α f ∧
    termNorm U ν α f ≤ ENNReal.ofReal (2 ^ (|exponent ν α| / 2)) *
        eLpNorm (weightedPartial U ν α f) 2 (vol U) := by
  constructor
  · let c : ℝ := 2 ^ (-|exponent ν α| / 2)
    have hc : 0 ≤ c := by unfold c; positivity
    rw [show ENNReal.ofReal (2 ^ (-|exponent ν α| / 2)) = ‖c‖ₑ from
      (by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hc]), ← eLpNorm_const_smul]
    apply eLpNorm_mono
    intro x
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc, weightedPartial, norm_smul, term,
      norm_smul, Real.norm_of_nonneg (factor_pos _ _ _).le,
      Real.norm_of_nonneg (multiplier_pos _ _ _).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (powers_comparison x (exponent ν α)).1 (norm_nonneg _)
  · apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    exact .of_forall fun x => by
      rw [term, weightedPartial, norm_smul, norm_smul, Real.norm_of_nonneg (factor_pos _ _ _).le,
        Real.norm_of_nonneg (multiplier_pos _ _ _).le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (powers_comparison x (exponent ν α)).2 (norm_nonneg _)

theorem mem_iff : Mem U s ν f ↔ MemWeighted U s ν f := by
  rw [Mem, MemWeighted, multiNorm_finite_iff, weightedNorm_finite_iff]
  refine and_congr_right fun _ => forall_congr' fun α => ?_
  obtain ⟨hl, hu⟩ := term_comparison U ν α.val f
  constructor
  · intro hm
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hl
    exact hm.ne (top_le_iff.mp hl)
  · exact fun h => hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)

theorem Mem.term_mem [CompleteSpace E] (h : Mem U s ν f) (α : JetIndex s) :
    MemLp (term U ν α.val f) 2 (vol U) :=
  ⟨(continuous_multiplier ν α.val).aestronglyMeasurable.smul
    (h.1.derivative_local α).aestronglyMeasurable, multiNorm_finite_iff.mp h.2 α⟩

end Curvature.Extension.Classical
