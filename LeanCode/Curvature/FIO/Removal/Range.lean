import Curvature.FIO.Removal.Tail
import Curvature.Analysis.Operator
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Surjectivity from testing the cutoff error

Theorem `sc:fio:actual-inverse`. The chosen preimage may depend on
the cutoff. Take the limit with a fixed test function first. Density
then applies to the remaining inequality in the test variable.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.FIO.Removal
open Sobolev (pairing)

variable (T : ℕ+ → Scalar →L[ℂ] Scalar) (M : Scalar →L[ℂ] Scalar)

def Tests (T : ℕ+ → Scalar →L[ℂ] Scalar) (M : Scalar →L[ℂ] Scalar) : Prop :=
  ∀ (v : Scalar) (u : X → ℂ), ⇑v =ᵐ[volume] u → HasCompactSupport u → ContDiff ℝ ∞ u →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ+) (f : Scalar),
      ‖pairing ℂ (T n f - M f) v‖ ≤ C * tail n * ‖f‖

theorem perpendicular_bound {y : Scalar} (hy : y ∈ M.rangeᗮ)
    (n : ℕ+) (f : Scalar) (he : T n f = y) (hf : ‖f‖ ≤ 2 * ‖y‖) (v : Scalar) :
    ‖pairing ℂ y y‖ ≤ ‖pairing ℂ (T n f - M f) v‖ +
      ‖y-v‖ * ((1+2*‖M‖) * ‖y‖) := by
  have ho : ⟪y,M f⟫_ℂ = 0 := ((Submodule.mem_orthogonal' _ _).mp hy) _ ⟨f,rfl⟩
  have hi : pairing ℂ y y = pairing ℂ (T n f - M f) v +
      pairing ℂ (T n f - M f) (y-v) := by
    rw [pairing,pairing,pairing,← inner_add_left,add_sub_cancel,he,inner_sub_right,ho,sub_zero]
  have hb : ‖T n f - M f‖ ≤ (1+2*‖M‖) * ‖y‖ := by
    rw [he]
    refine (norm_sub_le ..).trans ?_
    have h := (M.le_opNorm f).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
    linarith
  rw [hi]
  exact (norm_add_le ..).trans (add_le_add le_rfl ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))))

theorem perpendicular_zero
    (hN : ∀ᶠ n in atTop, ∀ y, ∃ f, T n f = y ∧ ‖f‖ ≤ 2 * ‖y‖)
    (ht : Tests T M) {y : Scalar} (hy : y ∈ M.rangeᗮ) : y = 0 := by
  have hd : Dense {v : Scalar | ∃ u : X → ℂ, ⇑v =ᵐ[volume] u ∧
      HasCompactSupport u ∧ ContDiff ℝ ∞ u} := Lp.dense_hasCompactSupport_contDiff (by simp)
  have he : ‖pairing ℂ y y‖ ≤ ‖y-y‖ * ((1+2*‖M‖) * ‖y‖) := by
    refine closure_minimal (t := {v : Scalar | ‖pairing ℂ y y‖ ≤
      ‖y-v‖ * ((1+2*‖M‖) * ‖y‖)}) ?_
      (isClosed_le continuous_const (by fun_prop)) (hd y)
    rintro v ⟨u,hv,hk,hu⟩
    obtain ⟨C,hc,hb⟩ := ht v u hv hk hu
    have hl := (((tail_zero.const_mul C).mul_const (2*‖y‖)).add_const
      (‖y-v‖ * ((1+2*‖M‖) * ‖y‖)))
    simp only [mul_zero,zero_mul,zero_add] at hl
    apply ge_of_tendsto hl
    filter_upwards [hN] with n hn
    obtain ⟨f,hf,hf'⟩ := hn y
    exact (perpendicular_bound T M hy n f hf hf' v).trans (add_le_add
      ((hb n f).trans (mul_le_mul_of_nonneg_left hf' (mul_nonneg hc (tail_nonneg n)))) le_rfl)
  rw [sub_self,norm_zero,zero_mul] at he
  exact inner_self_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

theorem onto (hN : ∀ᶠ n in atTop, ∀ y, ∃ f, T n f = y ∧ ‖f‖ ≤ 2 * ‖y‖)
    (ht : Tests T M) {c : ℝ} (hc : 0 < c) (hl : ∀ f, c * ‖f‖ ≤ ‖M f‖) :
    Function.Bijective M := by
  obtain ⟨hi,_,_,hs⟩ := Operator.closed_range M hc hl
  exact ⟨hi, hs.mpr (eq_bot_iff.mpr fun _ hy => perpendicular_zero T M hN ht hy)⟩

end Curvature.FIO.Removal
