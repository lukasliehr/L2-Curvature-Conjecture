import Curvature.Wave.SobolevEnergy.Basic
import Curvature.Sobolev.Compatibility
import Curvature.Sobolev.Interpolation

/-!
# Frequency cutoffs on the real Sobolev scale

For `st:wave:projection`, construct the real-linear operator between
any two orders differing by at most one upward. The symbol is even,
so it preserves the conjugate-reflection condition for real data.
-/

open Filter MeasureTheory Set
noncomputable section

namespace Curvature.Wave

open Sobolev

namespace Projection

variable {d q : ℕ} {s r : ℝ}

/-- The exact cutoff in the normalized Fourier variable. -/
def cutoff (N : ℕ) (u : H d q s) (ξ : Eucl d) :=
  if weight ξ ≤ N then u.val.frequency ξ else 0

private theorem weighted_bound (N : ℕ) (h : r ≤ s+1) (u : H d q s) (ξ : Eucl d) :
    ‖weight ξ ^ r • cutoff N u ξ‖ ≤ (N : ℝ) * ‖u.val.stored ξ‖ := by
  by_cases hx : weight ξ ≤ N
  · rw [cutoff, if_pos hx, ← u.val.recover, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos ξ).le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (weight_pos ξ).le _), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (weight_pow_mono h ξ).trans ?_
    rw [Real.rpow_add (weight_pos ξ), Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (weight_pos ξ).le _)
  · rw [cutoff, if_neg hx, smul_zero, norm_zero]
    positivity

private theorem cut_exists (N : ℕ) (h : r ≤ s+1) (u : H d q s) :
    ∃ v : H d q r, v.val.frequency =ᵐ[volume] cutoff N u := by
  have hm : AEStronglyMeasurable (cutoff N u) volume := by
    change AEStronglyMeasurable ({ξ : Eucl d | weight ξ ≤ N}.indicator u.val.frequency) volume
    exact u.val.measurable_frequency.indicator (measurableSet_le continuous_weight.measurable
      measurable_const)
  have hi := (Lp.memLp u.val.stored).of_le_mul
    ((continuous_weight.measurable.pow_const r).aestronglyMeasurable.smul hm)
    (.of_forall (weighted_bound N h u))
  obtain ⟨v,hv,_⟩ := Hs.existsUnique_of_frequency hi
  refine ⟨⟨v,(Hs.mem_realSpace_iff_ae _ hv).mpr ?_⟩,hv⟩
  have he := (Hs.mem_realSpace_iff_ae u.val EventuallyEq.rfl).mp u.property
  filter_upwards [he] with ξ hξ
  by_cases hx : weight ξ ≤ N
  · simpa only [cutoff, weight_neg, if_pos hx] using hξ
  · simp [cutoff, hx]

private def sectionAt (N : ℕ) (h : r ≤ s+1) (u : H d q s) : H d q r :=
  (cut_exists N h u).choose

private theorem sectionAt_ae (N : ℕ) (h : r ≤ s+1) (u : H d q s) :
    (sectionAt N h u).val.frequency =ᵐ[volume] cutoff N u :=
  (cut_exists N h u).choose_spec

private theorem sectionAt_bound (N : ℕ) (h : r ≤ s+1) (u : H d q s) :
    ‖sectionAt N h u‖ ≤ (N : ℝ) * ‖u‖ := by
  change ‖(sectionAt N h u).val.stored‖ ≤ (N : ℝ) * ‖u.val.stored‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [sectionAt_ae N h u] with ξ hξ
  rw [← (sectionAt N h u).val.recover, hξ]
  exact weighted_bound N h u ξ

private theorem frequency_smul (c : ℝ) (u : H d q s) :
    (c • u : H d q s).val.frequency =ᵐ[volume] c • u.val.frequency := by
  filter_upwards [Lp.coeFn_smul c u.val.stored] with ξ hξ
  change weight ξ ^ (-s) • (c • u.val.stored) ξ = _
  rw [hξ, Pi.smul_apply, smul_comm]
  rfl

/-- The order on the domain and codomain is explicit. -/
def cut (N : ℕ) (h : r ≤ s+1) : H d q s →L[ℝ] H d q r := by
  let F : H d q s →ₗ[ℝ] H d q r :=
    { toFun := sectionAt N h
      map_add' := by
        intro u v
        apply Subtype.ext
        apply Hs.frequency_ext
        refine (sectionAt_ae N h (u+v)).trans (EventuallyEq.trans ?_
          (Hs.frequency_add (sectionAt N h u).val (sectionAt N h v).val).symm)
        filter_upwards [Hs.frequency_add u.val v.val, sectionAt_ae N h u, sectionAt_ae N h v]
          with ξ hξ hu hv
        change (if weight ξ ≤ N then (u.val + v.val).frequency ξ else 0) = _
        rw [Pi.add_apply, hu, hv, hξ]
        by_cases hx : weight ξ ≤ N <;> simp [cutoff, hx]
      map_smul' := by
        intro c u
        apply Subtype.ext
        apply Hs.frequency_ext
        refine (sectionAt_ae N h (c • u)).trans
          (EventuallyEq.trans ?_ (frequency_smul c (sectionAt N h u)).symm)
        filter_upwards [frequency_smul c u, sectionAt_ae N h u] with ξ hξ hu
        rw [cutoff, hξ, Pi.smul_apply, Pi.smul_apply, hu]
        by_cases hx : weight ξ ≤ N <;> simp [cutoff, hx] }
  exact F.mkContinuous N (sectionAt_bound N h)

theorem cut_ae (N : ℕ) (h : r ≤ s+1) (u : H d q s) :
    (cut N h u).val.frequency =ᵐ[volume] cutoff N u :=
  sectionAt_ae N h u

theorem cut_bound (N : ℕ) (h : r ≤ s+1) (u : H d q s) :
    ‖cut N h u‖ ≤ (N : ℝ) * ‖u‖ := sectionAt_bound N h u

end Projection

/-- Frequency projection on a single Sobolev order. -/
def project (N : ℕ) (s : ℝ) {d q : ℕ} : H d q s →L[ℝ] H d q s :=
  Projection.cut N (le_add_of_nonneg_right zero_le_one)

/-- The same cutoff with an extra order of regularity. -/
def projectGain (N : ℕ) (s : ℝ) {d q : ℕ} : H d q s →L[ℝ] H d q (s+1) :=
  Projection.cut N le_rfl

end Curvature.Wave
