import Curvature.Optical.Estimates.Cutoff
import Curvature.Sharp.Setting.Basic

/-!
# Translated cutoffs for the local massive estimate

Translate one fixed profile. The derivative has the same L² norm
at every centre by translation invariance. A countable dense set
of centres then gives the global essential supremum.
-/

open Filter MeasureTheory Set TopologicalSpace Metric
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.Massive.Slice.Localization

open Sharp (X)

structure Cutoff (a : X) (B : ℝ) where
  θ : X → ℝ
  smooth : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  one : ∀ x ∈ ball a 1, θ x = 1
  nonneg : ∀ x, 0 ≤ θ x
  bound : ∀ x, |θ x| ≤ 1
  derivative : ∀ x, ‖fderiv ℝ θ x‖ ≤ B
  derivative_L2 : eLpNorm (fderiv ℝ θ) 2 volume ≤ ENNReal.ofReal B

namespace Cutoff

theorem exists_uniform : ∃ B : ℝ, 1 ≤ B ∧ ∀ a : X, Nonempty (Cutoff a B) := by
  obtain ⟨χ,hχ,hk,_,hv,_,_,⟨D,hD⟩,_⟩ := dilated_cutoff 2
  have hc := hχ.continuous_fderiv (by simp)
  have hm : MemLp (fderiv ℝ χ) 2 volume := hc.memLp_of_hasCompactSupport (hk.fderiv ℝ)
  let B := max (max 1 D) (eLpNorm (fderiv ℝ χ) 2 volume).toReal
  refine ⟨B,le_max_of_le_left (le_max_left _ _),fun a => ?_⟩
  let θ (x : X) := χ (x - a)
  have hd : fderiv ℝ θ = (fderiv ℝ χ) ∘ (fun x => x-a) :=
    funext fun _ => fderiv_comp_sub (f := χ) a
  refine ⟨⟨θ,hχ.comp (contDiff_id.sub contDiff_const),?_,?_,fun x => (hv (x-a)).1.1,
    fun x => (abs_of_nonneg (hv (x-a)).1.1).trans_le (hv (x-a)).1.2,?_,?_⟩⟩
  · refine HasCompactSupport.intro (isCompact_closedBall a 2) (fun x hx => (hv (x-a)).2.2 ?_)
    rw [← dist_eq_norm]
    exact (lt_of_not_ge (show ¬dist x a ≤ 2 from hx)).le
  · intro x hx
    exact (hv (x-a)).2.1 (by rw [← dist_eq_norm]; exact (mem_ball.mp hx).le)
  · intro x
    rw [hd]
    exact (hD (mem_range_self (x-a))).trans (le_max_of_le_left (le_max_right _ _))
  · rw [hd,eLpNorm_comp_measurePreserving hm.1 (measurePreserving_sub_right volume a)]
    exact (ENNReal.ofReal_toReal hm.2.ne).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _))

variable {a : X} {B : ℝ}

theorem top (K : Cutoff a B) : eLpNorm K.θ ⊤ volume ≤ 1 := by
  rw [eLpNorm_exponent_top,← ENNReal.ofReal_one]
  exact eLpNormEssSup_le_of_ae_bound (.of_forall fun x => (Real.norm_eq_abs _).trans_le (K.bound x))

theorem global {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : X → W} {M : ℝ≥0∞}
    (h : ∀ a : X, ∃ K : Cutoff a B, eLpNorm (fun x => K.θ x • u x) ⊤ volume ≤ M) :
    eLpNorm u ⊤ volume ≤ M := by
  choose K hK using h
  have he (n : ℕ) : ∀ᵐ x ∂volume, ‖(K (denseSeq X n)).θ x • u x‖ₑ ≤ M := by
    have hn := hK (denseSeq X n)
    rw [eLpNorm_exponent_top] at hn
    exact (enorm_ae_le_eLpNormEssSup _ volume).mono fun _ hx => hx.trans hn
  rw [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_all_iff.mpr he] with x hx
  obtain ⟨n,hn⟩ := (denseRange_denseSeq X).exists_dist_lt x zero_lt_one
  simpa only [(K (denseSeq X n)).one x (mem_ball.mpr hn),one_smul] using hx n

end Cutoff
end Curvature.Optical.Massive.Slice.Localization
