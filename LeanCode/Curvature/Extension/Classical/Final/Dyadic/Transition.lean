import Curvature.Extension.Classical.Final.Dyadic.Scaling

/-!
# Contractive recovery on the transition annulus

Division of the argument by four sends the closed transition annulus
into the fixed annulus. Each derivative and each Hölder quotient costs
at most one, also when the tensor slot is divided by four.
-/

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology Real

namespace Curvature.Extension.Classical.Final

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : X → E} {k : X → F} {m : ℕ} {t α C δ : ℝ} {x y : X}

def quarter (x : X) := (4 : ℝ)⁻¹ • x

theorem quarter_four (x : X) : (4 : ℝ) • quarter x = x :=
  smul_inv_smul₀ (by norm_num : (4 : ℝ) ≠ 0) _

theorem quarter_ne (h : x ≠ y) : quarter x ≠ quarter y := by
  intro he
  exact h ((quarter_four x).symm.trans ((congrArg ((4 : ℝ) • ·) he).trans (quarter_four y)))

theorem quarter_mem (hx : x ∈ shellTransition) : quarter x ∈ shellA := by
  rw [quarter, shellA, mem_setOf, norm_smul, Real.norm_of_nonneg (by norm_num)]
  constructor <;> linarith [hx.1,hx.2]

theorem quarter_dist (x y : X) : ‖quarter x - quarter y‖ ≤ ‖x - y‖ := by
  rw [quarter, quarter, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

private theorem holder_le_of_scaled {v : X → E} (hα : 0 ≤ α) {a : Weighted.Index → ℝ}
    (ha : ∀ β, 1 ≤ a β) (he : ∀ β x, classicalPartial β v (quarter x) = a β • classicalPartial β u x)
    (m : ℕ) : holderNorm shellTransition m α u ≤ holderNorm shellA m α v := by
  unfold holderNorm
  apply add_le_add <;> refine Finset.sum_le_sum fun β _ ↦ ?_
  · refine iSup₂_le fun x hx ↦ le_iSup₂_of_le (quarter x) (quarter_mem hx) ?_
    rw [he, enorm_le_iff_norm_le, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (ha _))]
    exact le_mul_of_one_le_left (norm_nonneg _) (ha _)
  · unfold holderSeminorm
    refine iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ iSup_le fun hxy ↦
      le_iSup₂_of_le (quarter x) (quarter_mem hx) <|
      le_iSup₂_of_le (quarter y) (quarter_mem hy) <| le_iSup_of_le (quarter_ne hxy) ?_
    apply ENNReal.ofReal_le_ofReal
    rw [he, he, ← smul_sub, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (ha _))]
    exact div_le_div₀ (by have := zero_le_one.trans (ha β.val); positivity)
      (le_mul_of_one_le_left (norm_nonneg _) (ha _))
      (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (quarter_ne hxy)) _)
      (Real.rpow_le_rpow (norm_nonneg _) (quarter_dist x y) hα)

theorem transition_metric (hu : ContDiff ℝ ∞ u) (hα : 0 ≤ α) (m : ℕ) :
    holderNorm shellTransition m α u ≤ holderNorm shellA m α (fun y ↦ u ((4:ℝ) • y)) := by
  apply holder_le_of_scaled (a := fun β ↦ (4:ℝ) ^ Weighted.degree β) hα
    (fun _ ↦ one_le_pow₀ (by norm_num))
  intro β x
  rw [partial_rescale hu (by norm_num), quarter_four]

theorem transition_tensor (hk : ContDiff ℝ ∞ k) (hα : 0 ≤ α) (m : ℕ) :
    holderNorm shellTransition m α k ≤
      holderNorm shellA m α (fun y ↦ (4:ℝ) • k ((4:ℝ) • y)) := by
  apply holder_le_of_scaled (a := fun β ↦ (4:ℝ) ^ (Weighted.degree β + 1)) hα
    (fun _ ↦ one_le_pow₀ (by norm_num))
  intro β x
  rw [partial_rescale_smul hk (by norm_num), quarter_four]

theorem AnnulusBound.transition (h : AnnulusBound u k m α C δ)
    (hα : 0 ≤ α) (hu : ContDiff ℝ ∞ u) (hk : ContDiff ℝ ∞ k) (hC : 0 ≤ C) (hδ : 0 ≤ δ) :
    holderNorm shellTransition m α u + holderNorm shellTransition m α k ≤
      ENNReal.ofReal (C * δ) :=
  (add_le_add (transition_metric hu hα m) (transition_tensor hk hα m)).trans
    ((h 4 le_rfl).trans (ENNReal.ofReal_le_ofReal (div_le_self (mul_nonneg hC hδ) (by norm_num))))

end Curvature.Extension.Classical.Final
