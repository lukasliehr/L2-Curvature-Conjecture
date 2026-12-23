import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Inversion of a cap comparison family

Lemma `st:x3-161:cap-inverse`. The cap norms are given by seminorms `p_s` on the fixed space E which
are uniformly equivalent to its norm. If `A_sB_s` differs from the identity by at most one half in
the cap norm, the powers of the difference are contractions in the norm of E from some exponent
on, and the geometric sum shows that `A_sB_s` is invertible. The inverse of `A_s` has the bound `2B`
from the cap norm, and the resolvent identity gives the continuity of `s ↦ A_s⁻¹y`.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace Curvature.ProductSlab.Impulse

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A cap norm on E which is equivalent to the norm of E with factor M. -/
def CapNorm (p : Seminorm 𝕜 E) (M : ℝ) : Prop := ∀ y, M⁻¹ * ‖y‖ ≤ p y ∧ p y ≤ M * ‖y‖

section Unit

variable {p : Seminorm 𝕜 E} {M : ℝ} (hM : 1 ≤ M) (hp : CapNorm p M)
include hM hp

theorem CapNorm.norm_le (y : E) : ‖y‖ ≤ M * p y := by
  have h := mul_le_mul_of_nonneg_left (hp y).1 (zero_le_one.trans hM)
  rwa [mul_inv_cancel_left₀ (zero_lt_one.trans_le hM).ne'] at h

omit hM hp in
/-- The lower bound of an operator close to the identity in a cap norm. -/
theorem lower_of_close {U : E →L[𝕜] E} (h : ∀ y, p (U y - y) ≤ 1 / 2 * p y) (y : E) :
    p y ≤ 2 * p (U y) := by
  have h₁ : p y ≤ p (U y) + p (U y - y) := by
    have h₂ := map_sub_le_add p (U y) (U y - y)
    rwa [sub_sub_cancel] at h₂
  linarith [h y]

/-- An operator which is close to the identity in a cap norm is invertible. -/
theorem isUnit_of_close [CompleteSpace E] {U : E →L[𝕜] E}
    (h : ∀ y, p (U y - y) ≤ 1 / 2 * p y) : IsUnit U := by
  have hpow (k : ℕ) (y : E) : p (((1 - U) ^ k) y) ≤ (1 / 2) ^ k * p y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp]
      have h₁ : p ((1 - U) (((1 - U) ^ k) y)) ≤ 1 / 2 * p (((1 - U) ^ k) y) := by
        rw [sub_apply,one_apply_eq_self,map_sub_rev]
        exact h _
      calc _ ≤ 1 / 2 * p (((1 - U) ^ k) y) := h₁
        _ ≤ 1 / 2 * ((1 / 2) ^ k * p y) := by gcongr
        _ = (1 / 2) ^ (k + 1) * p y := by ring
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hn (k : ℕ) : ‖(1 - U) ^ k‖ ≤ M * M * (1 / 2) ^ k := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    calc _ ≤ M * p (((1 - U) ^ k) y) := hp.norm_le hM _
      _ ≤ M * ((1 / 2) ^ k * (M * ‖y‖)) := by
        gcongr
        exact (hpow k y).trans (by gcongr; exact (hp y).2)
      _ = M * M * (1 / 2) ^ k * ‖y‖ := by ring
  have ht : Tendsto (fun k : ℕ => M * M * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul (M * M)
    rwa [mul_zero] at h₁
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have hu : IsUnit (1 - (1 - U) ^ k) := isUnit_one_sub_of_norm_lt_one ((hn k).trans_lt hk)
  have hc : Commute (1 - (1 - U)) (∑ i ∈ Finset.range k, (1 - U) ^ i) :=
    (Commute.sum_right _ _ _ fun i _ =>
      ((Commute.one_left _).sub_left (Commute.refl _)).pow_right i)
  rw [← mul_neg_geom_sum,hc.isUnit_mul_iff,sub_sub_cancel] at hu
  exact hu.1

end Unit

/-- Lemma `st:x3-161:cap-inverse`. The parameter runs through a compact interval J of real times,
the cap norms are uniformly equivalent to the norm of E, `|B_sy| ≤ B|y|_s` and
`|A_sB_sy - y|_s ≤ ½|y|_s`. Then every `A_s` is a bounded isomorphism, `|A_s⁻¹y| ≤ 2B|y|_s`, and
the inverse is continuous in s on every fixed vector. -/
theorem cap_inverse [CompleteSpace E] {r r' : ℝ} (p : Icc r r' → Seminorm 𝕜 E) {M B : ℝ}
    (hM : 1 ≤ M) (hp : ∀ s, CapNorm (p s) M) (hB : 0 ≤ B) (A : Icc r r' → X →L[𝕜] E)
    (hA : ∀ h, Continuous fun s => A s h) (C : Icc r r' → E ≃L[𝕜] X)
    (hC : ∀ s y, ‖C s y‖ ≤ B * p s y) (h : ∀ s y, p s (A s (C s y) - y) ≤ 1 / 2 * p s y) :
    (∀ s, (A s).IsInvertible) ∧ (∀ s y, ‖(A s).inverse y‖ ≤ 2 * B * p s y) ∧
      ∀ y, Continuous fun s => (A s).inverse y := by
  have hu (s) : IsUnit ((A s).comp (C s : E →L[𝕜] X)) := isUnit_of_close hM (hp s) (h s)
  have hi (s) : (A s).IsInvertible := by
    obtain ⟨u,hu⟩ := hu s
    refine ⟨(C s).symm.trans (ContinuousLinearEquiv.unitsEquiv 𝕜 E u),?_⟩
    ext x
    change (u : E →L[𝕜] E) ((C s).symm x) = A s x
    rw [hu]
    exact congrArg (A s) ((C s).apply_symm_apply x)
  have hb (s) (y : E) : ‖(A s).inverse y‖ ≤ 2 * B * p s y := by
    have he : C s ((C s).symm ((A s).inverse y)) = (A s).inverse y := (C s).apply_symm_apply _
    have h₁ := lower_of_close (U := (A s).comp (C s : E →L[𝕜] X)) (h s)
      ((C s).symm ((A s).inverse y))
    have h₂ : (A s).comp (C s : E →L[𝕜] X) ((C s).symm ((A s).inverse y)) = y := by
      change A s (C s ((C s).symm ((A s).inverse y))) = y
      rw [he,(hi s).self_apply_inverse]
    rw [h₂] at h₁
    calc ‖(A s).inverse y‖ = ‖C s ((C s).symm ((A s).inverse y))‖ := by rw [he]
      _ ≤ B * p s ((C s).symm ((A s).inverse y)) := hC s _
      _ ≤ B * (2 * p s y) := by gcongr
      _ = 2 * B * p s y := by ring
  refine ⟨hi,hb,fun y => continuous_iff_continuousAt.mpr fun t => ?_⟩
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hd (s) : (A s).inverse y - (A t).inverse y =
      (A s).inverse (A t ((A t).inverse y) - A s ((A t).inverse y)) := by
    rw [map_sub,(hi t).self_apply_inverse,(hi s).inverse_apply_self]
  have hl : Tendsto (fun s => 2 * B * (M * ‖A t ((A t).inverse y) - A s ((A t).inverse y)‖)) (𝓝 t)
      (𝓝 0) := by
    have h₁ := ((((hA ((A t).inverse y)).tendsto t).const_sub
      (A t ((A t).inverse y))).norm.const_mul M).const_mul (2 * B)
    rwa [sub_self,norm_zero,mul_zero,mul_zero] at h₁
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
    hl)
  rw [hd]
  exact (hb s _).trans (by gcongr; exact (hp s _).2)

end Curvature.ProductSlab.Impulse
