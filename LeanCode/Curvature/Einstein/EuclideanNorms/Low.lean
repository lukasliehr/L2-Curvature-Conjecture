import Curvature.Einstein.EuclideanNorms.Basic
import Curvature.Weighted.MetricGradients

/-!
# Dimension-free low-order bounds for Euclidean arrays

For `st:fd029-1:euclidean-norms`, the weak gradient agrees in norm
with the first ordered array. Apply homogeneous Sobolev first to
the field and then to its first array, and interpolate at exponent 3.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Real
noncomputable section

namespace Curvature.Weighted

open Sobolev (S₃ S₃_pos)

def euclideanConstant : ℝ≥0∞ :=
  max 1 (max C₂ (ENNReal.ofReal S₃ * ENNReal.ofReal (√2)))

theorem euclideanConstant_finite : euclideanConstant < ⊤ :=
  max_lt ENNReal.one_lt_top (max_lt C₂_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

theorem one_le_euclideanConstant : 1 ≤ euclideanConstant := le_max_left _ _

theorem C₂_le_euclideanConstant : C₂ ≤ euclideanConstant :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem sobolev_le_euclideanConstant :
    ENNReal.ofReal S₃ * ENNReal.ofReal (√2) ≤ euclideanConstant :=
  (le_max_right _ _).trans (le_max_right _ _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : X → E} {N : ℝ≥0∞}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem third_le (hm : AEStronglyMeasurable f volume)
    (h₂ : eLpNorm f 2 volume ≤ N) (h₆ : eLpNorm f 6 volume ≤ N) :
    eLpNorm f 3 volume ≤ N := by
  refine (three_between hm).trans ((mul_le_mul'
    (ENNReal.rpow_le_rpow h₂ (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow h₆ (by norm_num : (0:ℝ) ≤ 1/2))).trans_eq ?_)
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2:ℝ)+1/2 = 1 by norm_num,ENNReal.rpow_one]

private theorem six_le (hf : LocalSobolev ⊤ 1 f) (hn : N < ⊤)
    (h₂ : eLpNorm f 2 volume ≤ N)
    (hg : eLpNorm (gradient ⊤ f) 2 volume ≤ ENNReal.ofReal (√2) * N) :
    eLpNorm f 6 volume ≤ euclideanConstant * N ∧ eLpNorm f 3 volume ≤ euclideanConstant * N := by
  letI := FiniteDimensional.complete ℝ E
  have hm : AEStronglyMeasurable f volume := by simpa [vol_top] using hf.localL2.aestronglyMeasurable
  have hw : MemLp (fun x => (Real.sqrt (1 + ‖x‖^2))⁻¹ • f x) 2 volume := by
    refine (show MemLp f 2 volume from ⟨hm,h₂.trans_lt hn⟩).mono
      ((weight_smooth.continuous.inv₀ (fun x => (weight_pos x).ne')).aestronglyMeasurable.smul hm) ?_
    exact Eventually.of_forall fun x => by
      change ‖(weight x)⁻¹ • f x‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos x).le)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (weight_ge_one x))
  have hg' : MemLp (gradient ⊤ f) 2 volume := by
    refine memLp_piLp_iff.mpr fun i => ⟨?_,?_⟩
    · rw [← vol_top]
      exact (hf.weak_gradient.2 i).target.aestronglyMeasurable
    · exact (eLpNorm_mono fun x => PiLp.norm_apply_le (gradient ⊤ f x) i).trans_lt
        (hg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn))
  have h₆ := (Sobolev.sobolev_three hf.weak_gradient hg' (.inr hw)).2
  have hs : eLpNorm f 6 volume ≤ euclideanConstant * N := by
    refine (h₆.trans (mul_le_mul_right hg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left sobolev_le_euclideanConstant _
  exact ⟨hs,third_le hm (h₂.trans ((one_mul N).symm.le.trans
    (mul_le_mul_left one_le_euclideanConstant _))) hs⟩

theorem MemSobolev.six_three (hf : MemSobolev ⊤ 1 f) :
    eLpNorm f 6 volume ≤ euclideanConstant * unweightedNorm ⊤ 1 f ∧
    eLpNorm f 3 volume ≤ euclideanConstant * unweightedNorm ⊤ 1 f := by
  letI := FiniteDimensional.complete ℝ E
  apply six_le hf.1 hf.2
  · rw [← vol_top]; exact value_le_unweightedNorm _ _ _
  · rw [eLpNorm_congr_norm_ae (g := ordered ⊤ 1 f)
      (Eventually.of_forall (gradient_eq_ordered ⊤ f))]
    exact (hf.1.ordered_one_bound le_rfl).trans
      ((one_mul _).symm.le.trans (mul_le_mul_left (ENNReal.one_le_ofReal.mpr
        (Real.one_le_sqrt.mpr (by norm_num))) _))

theorem MemSobolev.first_six_three (hf : MemSobolev ⊤ 2 f) :
    eLpNorm (ordered ⊤ 1 f) 6 volume ≤ euclideanConstant * unweightedNorm ⊤ 2 f ∧
    eLpNorm (ordered ⊤ 1 f) 3 volume ≤ euclideanConstant * unweightedNorm ⊤ 2 f := by
  letI := FiniteDimensional.complete ℝ E
  apply six_le hf.1.ordered_one hf.2 (hf.1.ordered_one_bound (by norm_num))
  rw [← vol_top,eLpNorm_congr_norm_ae hf.1.ordered_two_norm]
  simpa only [Nat.factorial_two,Nat.cast_ofNat] using hf.1.ordered_bound (le_refl 2)

theorem MemSobolev.sup_bound (hf : MemSobolev ⊤ 2 f) :
    eLpNorm f ∞ volume ≤ euclideanConstant * unweightedNorm ⊤ 2 f := by
  obtain ⟨g,hg,he,hb⟩ := hf.exists_continuous_two
  rw [← eLpNorm_congr_ae he,← Sobolev.continuous_sup_eq_eLpNorm hg]
  exact (iSup_le hb).trans (mul_le_mul_left C₂_le_euclideanConstant _)

end Curvature.Weighted
