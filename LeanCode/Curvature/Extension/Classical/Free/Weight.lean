import Curvature.Extension.Classical.Seed
import Curvature.Extension.Ball
import Curvature.Sobolev.WeightedEmbedding

/-!
# Weighted bounds for the free extension

Lemma 42.4(1),(3) (`st:classical-extension:free`). All the classical
partial derivatives of a smooth compact extension have support in
the same closed ball. The bound on the weights is uniform over all
multi-indices through the prescribed order.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} {x : X}

def weightBound (m : ℕ) (ν : ℝ) : ℝ := (9 / 4 : ℝ) ^ (|ν| + 3 / 2 + m)

theorem weightBound_pos (m : ℕ) (ν : ℝ) : 0 < weightBound m ν := by
  unfold weightBound
  positivity

theorem multiplier_bound (m : ℕ) (ν : ℝ) (α : JetIndex m) (hx : ‖x‖ < 5 / 4) :
    multiplier ν α.val x ≤ weightBound m ν := by
  have hp : 1 ≤ p x := le_add_of_nonneg_right (norm_nonneg _)
  have h : p x ≤ 9 / 4 := by unfold p; linarith
  have ha : (degree α.val : ℝ) ≤ m := by exact_mod_cast Weighted.mem_indices.mp α.property
  exact (Real.rpow_le_rpow_of_exponent_le hp
    (show exponent ν α.val ≤ |ν| + 3 / 2 + m by unfold exponent; linarith [neg_le_abs ν])).trans
      (Real.rpow_le_rpow (p_pos x).le h (by positivity))

theorem multiNorm_of_support (hf : ContDiff ℝ (∞ : ℕ∞ω) f)
    (hs : tsupport f ⊆ (B (5/4) : Set X)) (m : ℕ) (ν : ℝ) :
    multiNorm ⊤ m ν f ≤ ENNReal.ofReal (weightBound m ν) * unweightedNorm ⊤ m f := by
  have hC := (weightBound_pos m ν).le
  apply Ball.en_le_of_sq_le
  rw [multiNorm_sq, multiSq, mul_pow, unweightedNorm_sq, unweightedSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [← mul_pow]
  apply ENNReal.pow_le_pow_left
  rw [show ENNReal.ofReal (weightBound m ν) = ‖weightBound m ν‖ₑ from
    (by rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hC]), ← eLpNorm_const_smul]
  apply eLpNorm_mono_ae
  filter_upwards [Ball.classical_partial (Ω := ⊤) hf.contDiffOn α.val] with x hx
  rw [term, Pi.smul_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (multiplier_pos _ _ _).le, Real.norm_of_nonneg hC]
  by_cases hm : x ∈ tsupport f
  · exact mul_le_mul_of_nonneg_right (multiplier_bound m ν α (hs hm)) (norm_nonneg _)
  have hz : iteratedFDeriv ℝ (degree α.val) f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hm (tsupport_iteratedFDeriv_subset _ h))
  have h := Ball.coordinate_le_iteratedFDeriv α.val (hf.contDiffAt (x := x))
  rw [hz, norm_zero] at h
  rw [hx, le_antisymm h (norm_nonneg _), mul_zero, mul_zero]

theorem support_narrow (c : Choices) :
    closedBall 0 (1 + c.width) ⊆ (B (5/4) : Set X) := by
  intro x hx
  change ‖x‖ < 5 / 4
  linarith [mem_closedBall_zero_iff.mp hx, c.width_range.2]

theorem weighted_extend (c : Choices) (m : ℕ) (ν : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : X → Sym, Ball.SmoothData f →
      multiNorm ⊤ m ν (Ball.extend c.width f) ≤ ENNReal.ofReal C * unweightedNorm (B 1) m f := by
  obtain ⟨L, hL, hL'⟩ := Ball.all_orders.{0} c.width_range.1 c.width_range.2 m
  have hC := weightBound_pos m ν
  refine ⟨weightBound m ν * L, mul_pos hC (zero_lt_one.trans_le hL), fun f hf => ?_⟩
  apply (multiNorm_of_support (Ball.smooth_extend c.width_range.1 c.width_range.2 hf)
    ((Ball.extend_support c.width_range.1 f).trans (support_narrow c)) m ν).trans
  rw [ENNReal.ofReal_mul hC.le, mul_assoc]
  exact mul_le_mul_right (hL' f hf) _

namespace Data

variable (d : Data) (c : Choices)

theorem perturbation_data : Ball.SmoothData d.perturbation :=
  ⟨_, d.perturbation, d.domain.isOpen, d.contains, d.perturbation_smooth, fun _ _ => rfl⟩

theorem k_data : Ball.SmoothData d.k :=
  ⟨_, d.k, d.domain.isOpen, d.contains, d.k_smooth, fun _ _ => rfl⟩

theorem qFree_smooth : ContDiff ℝ (∞ : ℕ∞ω) (d.qFree c) :=
  Ball.smooth_extend c.width_range.1 c.width_range.2 d.perturbation_data

theorem kFree_smooth : ContDiff ℝ (∞ : ℕ∞ω) (d.kFree c) :=
  Ball.smooth_extend c.width_range.1 c.width_range.2 d.k_data

theorem qFree_support : tsupport (d.qFree c) ⊆ closedBall 0 (1 + c.width) :=
  Ball.extend_support c.width_range.1 _

theorem kFree_support : tsupport (d.kFree c) ⊆ closedBall 0 (1 + c.width) :=
  Ball.extend_support c.width_range.1 _

theorem qFree_mem (m : ℕ) (ν : ℝ) : Mem ⊤ m ν (d.qFree c) := by
  obtain ⟨C, _, hC⟩ := weighted_extend c m ν
  exact ⟨(Ball.memSobolev_extend c.width_range.1 c.width_range.2 d.perturbation_data m).1,
    (hC _ d.perturbation_data).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (d.perturbation_data.memSobolev m).2)⟩

theorem kFree_mem (m : ℕ) (ν : ℝ) : Mem ⊤ m ν (d.kFree c) := by
  obtain ⟨C, _, hC⟩ := weighted_extend c m ν
  exact ⟨(Ball.memSobolev_extend c.width_range.1 c.width_range.2 d.k_data m).1,
    (hC _ d.k_data).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (d.k_data.memSobolev m).2)⟩

end Data
end Curvature.Extension.Classical
