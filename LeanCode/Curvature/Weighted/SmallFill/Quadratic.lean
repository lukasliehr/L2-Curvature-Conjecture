import Curvature.Weighted.SmallFill.Tail
import Curvature.Measure.Holder

/-!
# Weighted estimate for the quadratic first-derivative term

For `st:fd204-1:small-fill` use the weighted sixth and unweighted
third power bounds for the same ordered first derivative. The
resulting estimate is quadratic in the original weighted norm.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Weighted.ExteriorCutoff

open Extension.Ball.Density (D₁ D₂ D₁_continuous D₂_continuous)
open Sobolev (S₃)
open Anchored (MemA)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f u : X → E} {C : ℝ}

def quadraticConstant : ℝ≥0∞ :=
  ENNReal.ofReal ((1+√2)*S₃) * ENNReal.ofReal ((√2*S₃) ^ (1/2:ℝ))

theorem quadratic_finite : quadraticConstant ≠ ⊤ := by unfold quadraticConstant; finiteness

def squareTerm (f : X → E) (x : X) := weight x * ‖D₁ f x‖ ^ 2

theorem quadratic (hf : ContDiff ℝ ∞ f) (hm : MemA f) :
    eLpNorm (squareTerm f) 2 volume ≤ quadraticConstant * weightedNorm ⊤ 2 (-1/2) f ^ 2 := by
  letI : ENNReal.HolderTriple 6 3 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  obtain ⟨_,_,h₃,h₆,_,_,hm₃,hm₆⟩ := hm.metric_gradients
  have he := (local_all (Ω := ⊤) hf.contDiffOn 1).gradient_unique (first_weak hf.contDiffOn)
  rw [vol_top] at he
  refine (eLpNorm_le_mul_of_ae_le_mul (p := 6) (q := 3) hm₆.1 hm₃.1 zero_le_one ?_).trans ?_
  · filter_upwards [he] with x hx
    dsimp only [squareTerm]
    rw [Real.norm_of_nonneg (mul_nonneg (weight_pos x).le (sq_nonneg _)),norm_smul,
      Real.norm_of_nonneg (weight_pos x).le,← gradient_eq_ordered,hx,one_mul,sq,mul_assoc]
  · rw [ENNReal.ofReal_one,one_mul]
    exact (mul_le_mul' h₆ h₃).trans_eq (by unfold quadraticConstant; ring)

omit [FiniteDimensional ℝ E] in
theorem size_mono (hC : 0 ≤ C) (h : ∀ x, ‖u x‖ ≤ C * ‖f x‖) (d : ℝ) :
    size ⊤ d u ≤ ENNReal.ofReal C * size ⊤ d f := by
  refine (length_bound (b := C • length d f) ?_).trans_eq ?_
  · intro y _
    have hw := Real.rpow_pos_of_pos (weight_pos y) d
    simp only [length,Pi.smul_apply,smul_eq_mul,powWeight_norm]
    exact (mul_le_mul_of_nonneg_left (h y) hw.le).trans_eq (mul_left_comm _ _ _)
  · rw [eLpNorm_const_smul,Real.enorm_of_nonneg hC,length_size]

theorem second_chain_size (hf : ContDiff ℝ ∞ f) (hm : MemA f)
    (hC : 0 ≤ C) (hh : ∀ x, ‖D₂ u x‖ ≤ C * (‖D₂ f x‖ + ‖D₁ f x‖ ^ 2)) :
    size ⊤ 1 (D₂ u) ≤ ENNReal.ofReal C *
      (size ⊤ 1 (D₂ f) + quadraticConstant * weightedNorm ⊤ 2 (-1/2) f ^ 2) := by
  have hg := length_meas (Ω := ⊤) (D₂_continuous hf).continuousOn 1
  have hs : AEStronglyMeasurable (squareTerm f) (vol ⊤) :=
    (weight_smooth.continuous.mul ((D₁_continuous hf).norm.pow 2)).aestronglyMeasurable
  refine (length_bound (b := C • (length 1 (D₂ f) + squareTerm f)) ?_).trans ?_
  · intro x _
    simp only [length,Pi.smul_apply,smul_eq_mul,Pi.add_apply,powWeight_norm,Real.rpow_one,squareTerm]
    exact (mul_le_mul_of_nonneg_left (hh x) (weight_pos x).le).trans_eq (by ring)
  · rw [eLpNorm_const_smul,Real.enorm_of_nonneg hC]
    apply mul_le_mul_right
    refine (eLpNorm_add_le hg hs (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
    rw [length_size]
    exact add_le_add le_rfl (by rw [vol_top]; exact quadratic hf hm)

theorem chain_size (hf : ContDiff ℝ ∞ f) (hm : MemA f) (hu : ContDiff ℝ ∞ u) (hC : 0 ≤ C)
    (h : ∀ x, ‖u x‖ ≤ C * ‖f x‖ ∧ ‖D₁ u x‖ ≤ C * ‖D₁ f x‖ ∧
      ‖D₂ u x‖ ≤ C * (‖D₂ f x‖ + ‖D₁ f x‖ ^ 2)) :
    weightedNorm ⊤ 2 (-1/2) u ≤ ENNReal.ofReal C *
      (total ⊤ 2 f + quadraticConstant * weightedNorm ⊤ 2 (-1/2) f ^ 2) := by
  apply (norm_two_le hu).trans
  rw [total_two (Ω := ⊤) hu.contDiffOn,total_two (Ω := ⊤) hf.contDiffOn]
  exact (add_le_add (add_le_add (size_mono hC (fun x => (h x).1) (-1))
    (size_mono hC (fun x => (h x).2.1) 0))
    (second_chain_size hf hm hC (fun x => (h x).2.2))).trans_eq (by ring)

end Curvature.Weighted.ExteriorCutoff
