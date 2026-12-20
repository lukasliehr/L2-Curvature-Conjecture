import Curvature.Extension.Classical.Translation.Basic

/-!
# Norms of the translated low-order fields

For `st:classical-extension:smooth`, every occupied slot in either
low norm has weight exponent in the interval [-1,1]. Each entry has
the same bound, so the Hilbert square sum retains the factor exactly.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {s : ℕ} {ν : ℝ} {ι : Type} [Fintype ι] {L : Layout s ι}

theorem translated_term_bound (h : X) (u : Space L E ν) (α : JetIndex s)
    (ha : |exponent ν α.val| ≤ 1) :
    termNorm ⊤ ν α.val (translateSpace h u).repr ≤
      ENNReal.ofReal (p h) * termNorm ⊤ ν α.val u.repr := by
  have he : (translateSpace h u).repr =ᵐ[vol ⊤] translate h u.repr :=
    ae_restrict_of_ae (translateSpace_repr h u)
  have hc := term_congr (translateSpace h u).mem.1 he ν α
  have hm := term_measurable u.mem.1 ν α
  rw [vol_top] at hm
  rw [termNorm, eLpNorm_congr_ae hc, termNorm, vol_top,
    ← eLpNorm_comp_measurePreserving hm (measurePreserving_add_right volume h)]
  have hd : derivative ⊤ α.val (translate h u.repr) =ᵐ[volume]
      translate h (derivative ⊤ α.val u.repr) := by
    simpa only [one_smul, one_pow, translate, add_comm h] using!
      u.mem.1.scaled_derivative 1 h zero_lt_one (mem_indices.mp α.property)
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
  filter_upwards [hd] with x hx
  simp only [Function.comp_apply, term, hx, translate, norm_smul,
    Real.norm_of_nonneg (multiplier_pos _ _ _).le]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (translated_power h x (exponent ν α.val)).trans
  apply mul_le_mul_of_nonneg_right _ (multiplier_pos _ _ _).le
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (show 1 ≤ p h from le_add_of_nonneg_right (norm_nonneg h)) ha

theorem norm_translateSpace (h : X) (u : Space L E ν)
    (ha : ∀ α : JetIndex s, |exponent ν α.val| ≤ 1) :
    ‖translateSpace h u‖ ≤ (1 + ‖h‖) * ‖u‖ := by
  change _ ≤ p h * ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (p_pos _).le (norm_nonneg _))).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [Space.norm_sq, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (p_pos _).le, Space.norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (translated_term_bound h u _ (ha _)) _

theorem norm_translateA (h : X) (u : A E) :
    ‖translateSpace h u‖ ≤ (1 + ‖h‖) * ‖u‖ := by
  apply norm_translateSpace
  intro α
  have hα : (degree α.val : ℝ) ≤ 2 := by exact_mod_cast mem_indices.mp α.property
  unfold exponent
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) (degree α.val))]

theorem norm_translateT (h : X) (u : T E) :
    ‖translateSpace h u‖ ≤ (1 + ‖h‖) * ‖u‖ := by
  apply norm_translateSpace
  intro α
  have hα : (degree α.val : ℝ) ≤ 1 := by exact_mod_cast mem_indices.mp α.property
  unfold exponent
  rw [abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) (degree α.val))]

theorem norm_translateP (h : X) (u : P) :
    ‖translateP h u‖ ≤ (1 + ‖h‖) * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 u, mul_add,
    ← mul_pow, ← mul_pow, translateP_fst, translateP_snd]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_translateA h u.fst) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_translateT h u.snd) _)

theorem norm_translateCorrection (h : X) (z : Correction) :
    ‖translateCorrection h z‖ ≤ (1 + ‖h‖) * ‖z‖ := norm_translateP h z.val

end Curvature.Extension.Classical
