import Curvature.Harmonic.Finish.Energy.Norms
import Curvature.Elliptic.Space
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Whole-space bounds for the correction and coefficient

For `st:fd019-3:finish-chart`, use the whole-space elliptic estimate
on the actual smooth representative. Its gradient and Hessian are the
two ordered arrays in the same H² norm. This directly controls the
pointwise supremum without converting to a multi-index norm.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish
open Sobolev Extension.Ball.Density
open RicciCoordinates (Mat)

section Data
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : X → E}

theorem h2_value (W : X → E) : eLpNorm W 2 volume ≤ h2 univ W := by
  simpa only [Measure.restrict_univ] using value_le_h2 univ W

theorem h2_first (W : X → E) : eLpNorm (D₁ W) 2 volume ≤ h2 univ W := by
  simpa only [Measure.restrict_univ] using first_le_h2 univ W

theorem h2_second (W : X → E) : eLpNorm (D₂ W) 2 volume ≤ h2 univ W := by
  simpa only [Measure.restrict_univ] using second_le_h2 univ W

theorem h2_compact (hs : ContDiff ℝ ∞ W) (hk : HasCompactSupport W) : h2 univ W < ⊤ := by
  refine (h2_le_sum _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨?_,?_⟩,?_⟩)
  · exact (hs.continuous.memLp_of_hasCompactSupport hk).2
  · exact ((D₁_continuous hs).memLp_of_hasCompactSupport (D₁_compact hk)).2
  · exact ((D₂_continuous hs).memLp_of_hasCompactSupport (D₂_compact hk)).2

theorem h2_ordered_data (hs : ContDiff ℝ ∞ W) (h : h2 univ W < ⊤) :
    OrderedData ⊤ 2 2 W (D₁ W) (D₂ W) := by
  refine ⟨⟨hs.continuous.aestronglyMeasurable,(value_le_h2 _ _).trans_lt h⟩,
    ⟨(D₁_continuous hs).aestronglyMeasurable,(first_le_h2 _ _).trans_lt h⟩,
    ⟨(D₂_continuous hs).aestronglyMeasurable,(second_le_h2 _ _).trans_lt h⟩,
    fun _ => ⟨hs.continuous.locallyIntegrable.locallyIntegrableOn _, fun i =>
      hasWeakDeriv_of_contDiffOn (hs.of_le (by simp)).contDiffOn (axis i)⟩, fun _ i j => ?_⟩
  have ht := hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  refine (directional_weak ht.contDiffOn (vs := [axis i, axis j]) le_rfl).congr
    EventuallyEq.rfl (.of_forall fun x => ?_)
  exact H_apply hs.contDiffAt (axis i) (axis j)

end Data

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : X → E}

private theorem to_elliptic (hs : ContDiff ℝ ∞ W) (h : h2 univ W < ⊤) :
    ∃ u : Elliptic.X ℝ E, W = u.representative ∧
      ⇑u.gradient =ᵐ[volume] D₁ W ∧ ⇑u.hessian =ᵐ[volume] D₂ W := by
  have hw := h2_ordered_data hs h
  have h₀ : MemLp W 2 volume := ⟨hs.continuous.aestronglyMeasurable, (h2_value W).trans_lt h⟩
  have h₁ : MemLp (D₁ W) 2 volume :=
    ⟨(D₁_continuous hs).aestronglyMeasurable,(h2_first W).trans_lt h⟩
  have h₂ : MemLp (D₂ W) 2 volume :=
    ⟨(D₂_continuous hs).aestronglyMeasurable,(h2_second W).trans_lt h⟩
  have h₆ := (Homogeneous.h1_l6 ℝ (G := D₁ W) h₀ (hw.gradient (by decide)).2
    (fun i => h₁.eval_piLp i)).1
  obtain ⟨u,hu,hG,hT⟩ := Elliptic.X.exists_of_weak ℝ h₆ h₁ h₂ (hw.gradient (by decide))
    (hw.hessian le_rfl)
  exact ⟨u,u.representative_unique hs.continuous hu.symm,hG,hT⟩

theorem h2_sup (hs : ContDiff ℝ ∞ W) (h : h2 univ W < ⊤) (x : X) :
    ‖W x‖ ≤ Elliptic.C_X * (h2 univ W).toReal := by
  obtain ⟨u,hu,hG,hT⟩ := to_elliptic hs h
  have h₁ : ‖u.gradient‖ ≤ (h2 univ W).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hG]
    exact ENNReal.toReal_mono h.ne (h2_first W)
  have h₂ : ‖u.hessian‖ ≤ (h2 univ W).toReal := by
    rw [Lp.norm_def,eLpNorm_congr_ae hT]
    exact ENNReal.toReal_mono h.ne (h2_second W)
  have hp := Elliptic.C_X_pos
  calc
    ‖W x‖ ≤ ‖Elliptic.X.representativeL ℝ E u‖ := by
      rw [hu,← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (Elliptic.X.representativeL ℝ E u).toBCF.norm_coe_le_norm x
    _ ≤ _ := u.product_bound.trans <| by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul (Real.sqrt_le_sqrt h₁)
        (Real.sqrt_le_sqrt h₂) (by positivity) (by positivity)).trans_eq
        (Real.mul_self_sqrt ENNReal.toReal_nonneg)) hp.le

theorem h2_top (hs : ContDiff ℝ ∞ W) (h : h2 univ W < ⊤) :
    eLpNorm W ⊤ volume ≤ ENNReal.ofReal Elliptic.C_X * h2 univ W := by
  rw [← ENNReal.ofReal_toReal h.ne, ← ENNReal.ofReal_mul Elliptic.C_X_pos.le,
    eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall (h2_sup hs h))

theorem h2_six (hs : ContDiff ℝ ∞ W) (h : h2 univ W < ⊤) :
    eLpNorm (D₁ W) 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm (D₂ W) 2 volume := by
  obtain ⟨u,_,hG,hT⟩ := to_elliptic hs h
  rw [← eLpNorm_congr_ae hG, ← eLpNorm_congr_ae hT]
  simpa only [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp u.hessian).2.ne] using
    u.gradient_l6.2

private theorem fourth_power {F : Type*} [NormedAddCommGroup F] {v : X → F}
    (hv : Continuous v) :
    eLpNorm v 4 volume ^ 4 ≤ eLpNorm v 2 volume * eLpNorm v 6 volume ^ 3 := by
  have h₃ := eLpNorm_norm_rpow (μ := volume) (p := 2) v (by norm_num : (0:ℝ) < 3)
  have h₄ := eLpNorm_norm_rpow (μ := volume) (p := 1) v (by norm_num : (0:ℝ) < 4)
  norm_num [Real.rpow_ofNat, ENNReal.rpow_ofNat] at h₃ h₄
  have he : (fun x => ‖v x‖ ^ 4) = (fun x => ‖v x‖) • (fun x => ‖v x‖ ^ 3) :=
    funext fun _ => pow_succ' _ 3
  rw [← h₄, ← h₃, he, ← eLpNorm_norm v]
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (hv.norm.pow 3).aestronglyMeasurable hv.norm.aestronglyMeasurable

theorem h2_four (hs : ContDiff ℝ ∞ W) (h : h2 univ W < ⊤) :
    eLpNorm (D₁ W) 4 volume ≤ ENNReal.ofReal (1 + S₃) * h2 univ W := by
  let L := ENNReal.ofReal (1 + S₃) * h2 univ W
  have h₁ : eLpNorm (D₁ W) 2 volume ≤ L := (h2_first W).trans
    (le_mul_of_one_le_left zero_le (by rw [ENNReal.one_le_ofReal]; linarith [S₃_pos]))
  have h₂ : eLpNorm (D₁ W) 6 volume ≤ L := (h2_six hs h).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (h2_second W))
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 4)).mp
  rw [ENNReal.rpow_ofNat, ENNReal.rpow_ofNat, show (4:ℕ) = 3+1 from rfl, pow_succ' L]
  exact (fourth_power (D₁_continuous hs)).trans
    (mul_le_mul' h₁ (pow_le_pow_left₀ zero_le h₂ 3))

end Embedding

theorem matrix_h2_six {P : X → Mat 3} (hs : ContDiff ℝ ∞ P) (h : h2 univ P < ⊤) :
    eLpNorm (D₁ P) 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm (D₂ P) 2 volume := by
  letI := InteriorHessian.frobeniusInner 3
  exact h2_six hs h

end Curvature.Harmonic.Finish
