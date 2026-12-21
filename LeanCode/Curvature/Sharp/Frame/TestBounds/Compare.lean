import Curvature.Sharp.Frame.TestBounds.Correction

/-!
# Comparing Euclidean and leaf norms of the two derivative arrays

Apply the fibre comparison separately from the density transfer.
All norms below are converted to real numbers only after proving
finiteness on the side needed by the inequality.
-/

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Sharp.Frame
open Sobolev (L2Class axis Hs Gradient Complexified classicalGradient)
open Sobolev.Complexified (embed)
open PlaneSobolev (C)
variable {K : ℝ} {r : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 550000

namespace Leaf
variable (L : Leaf K) {f : X → ListSpace r}

private theorem lower_value {b : ℝ} (hb : 0 ≤ b) {A B : ℝ≥0∞}
    (hB : B < ⊤) (h : A ≤ ENNReal.ofReal b * B) : A.toReal ≤ b * B.toReal := by
  refine (ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB).ne h).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb]

theorem value_estimate (hf : MemLp f 2 volume) :
    let z := (eLpNorm f 2 volume).toReal
    let w := (eLpNorm f 2 L.P.μ).toReal
    z ≤ K*w ∧ w ≤ K*z := by
  have hh := leaf_two L.P f
  have he := hh.1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)
  have hk : √K ≤ K := (Real.sqrt_le_iff).mpr ⟨L.P.pos.le,
    by nlinarith [L.P.one_le]⟩
  exact ⟨(lower_value (Real.sqrt_nonneg _) he hh.2).trans
    (mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg),
    (lower_value (Real.sqrt_nonneg _) hf.2 hh.1).trans
    (mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg)⟩

theorem rows_estimate (hf : MemLp (L.rows f) 2 volume) :
    let v := (eLpNorm (L.rows f) 2 volume).toReal
    let y := (eLpNorm (L.gradLength f) 2 L.P.μ).toReal
    v ≤ K*y ∧ y ≤ K*v := by
  have he := leaf_two L.P (L.gradLength f)
  have h₀ : eLpNorm (L.rows f) 2 volume ≤
      ENNReal.ofReal (√K) * eLpNorm (L.gradLength f) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
    rw [Real.norm_of_nonneg (show 0 ≤ L.gradLength f x from norm_nonneg _)]
    exact (L.gradLength_bounds f x).1
  have h₁ : eLpNorm (L.gradLength f) 2 volume ≤
      ENNReal.ofReal (√K) * eLpNorm (L.rows f) 2 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => ?_) _
    rw [Real.norm_of_nonneg (show 0 ≤ L.gradLength f x from norm_nonneg _)]
    exact (L.gradLength_bounds f x).2
  have ha := h₀.trans (mul_le_mul_right he.2 _)
  have hb := he.1.trans (mul_le_mul_right h₁ _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),Real.mul_self_sqrt L.P.pos.le] at ha hb
  exact ⟨lower_value L.P.pos.le (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)) ha,
    lower_value L.P.pos.le hf.2 hb⟩

theorem gradient_estimate (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    {u : Hs.realSpace 1 2 (ListSpace r)} (hu : ⇑(Hs.realPhysical zero_le_one u) =ᵐ[volume] f) :
    let z := (eLpNorm f 2 volume).toReal
    let x := (eLpNorm (classicalGradient f) 2 volume).toReal
    let y := (eLpNorm (L.gradLength f) 2 L.P.μ).toReal
    x ≤ K*y + correctionCost K r * √(z*x) ∧
      y ≤ K*(x + correctionCost K r * √(z*x)) := by
  intro z x y
  have hc := Sobolev.classicalGradient_memLp (hf.of_le (by simp)) hk 2
  obtain ⟨hs,hb⟩ := L.shift_estimate hf hk
  have hr : MemLp (L.rows f) 2 volume := by rw [L.rows_eq]; exact hc.sub hs
  have hh := L.rows_estimate hr
  have he : (eLpNorm (L.shiftRows f) 2 volume).toReal ≤ correctionCost K r * √(z*x) := by
    have := L.P.pos
    exact hb.trans ((mul_le_mul_of_nonneg_left (euclidean_norms hf hk hu).2 (by positivity)).trans_eq
      (by rw [correctionCost,mul_assoc _ (C (1/2))]))
  have h₁ := eLpNorm_add_le hr.1 hs.1 (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have h₂ := eLpNorm_sub_le hc.1 hs.1 (by norm_num : (1:ℝ≥0∞) ≤ 2)
  rw [L.rows_eq,sub_add_cancel] at h₁
  rw [← L.rows_eq] at h₂
  have ha := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hr.2,hs.2⟩).ne h₁
  have hb' := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hc.2,hs.2⟩).ne h₂
  rw [ENNReal.toReal_add hr.2.ne hs.2.ne] at ha
  rw [ENNReal.toReal_add hc.2.ne hs.2.ne] at hb'
  exact ⟨ha.trans (add_le_add hh.1 he), hh.2.trans (mul_le_mul_of_nonneg_left
    (hb'.trans (add_le_add le_rfl he)) L.P.pos.le)⟩

end Leaf
end Curvature.Sharp.Frame
