import Curvature.FIO.Removal.Bound
import Curvature.FIO.Removal.Range
import Curvature.FIO.Removal.Strong
import Curvature.FIO.CutoffInverse

/-!
# Removing finite regularizations of a scalar branch

Theorem `sc:fio:actual-inverse`. The uncut operator keeps the
original lower bound. The inverses for finite cutoffs are used
only after the common cutoff threshold.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.FIO.Branch.Data
open Initial.Bounds (D)
open Initial.Differentiate (normalization)
open Removal (Tests)

variable (d : Data) (σ : Sign)
    (he : ∀ (N : Scale) (f : D), d.extension σ N f.val = d.regularized σ N f)
    (hl : ∀ f : D, 3/4 * ‖f.val‖^2 ≤ ‖d.regularized σ ⊤ f‖^2)
    (hn : ∀ᶠ n : ℕ+ in atTop, ∀ f, 1/2 * ‖f‖ ≤ ‖d.extension σ n f‖)

local notation "M" => d.extension σ ⊤
local notation "T" => (fun n : ℕ+ => d.extension σ n)

include he

theorem finite_inverse :
    (∀ᶠ n : ℕ+ in atTop, ∀ f, 1/2 * ‖f‖ ≤ ‖d.extension σ n f‖) →
    ∀ᶠ n : ℕ+ in atTop, Function.Bijective (T n) ∧
      ∃ R : Scalar →L[ℂ] Scalar, (∀ f, R (T n f) = f) ∧ (∀ y, T n (R y) = y) ∧ ‖R‖ ≤ 2 := by
  intro h
  filter_upwards [h] with n hh
  refine CutoffInverse.finite d σ n (T n) (fun f => ?_) hh
  change ⇑(d.extension σ n f.val) =ᵐ[volume] _
  rw [he]
  exact d.regularized_ae σ n f

include hl

theorem original_lower (f : Scalar) : √3/2 * ‖f‖ ≤ ‖M f‖ := by
  refine Cubes.close_lower (fun a => ?_) f
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  exact hl a

include hn

theorem remove (ht : Tests T M) :
    Function.Bijective M ∧ ∃ R : Scalar →L[ℂ] Scalar,
      (∀ f, R (M f) = f) ∧ (∀ y, M (R y) = y) ∧ ‖R‖ ≤ 2 / √3 := by
  have hp : 0 < √3 / 2 := by positivity
  have hb : ∀ᶠ n in atTop, ∀ y, ∃ f, T n f = y ∧ ‖f‖ ≤ 2 * ‖y‖ := by
    filter_upwards [d.finite_inverse σ he hn] with n hn'
    obtain ⟨R,_,hr,hR⟩ := hn'.2
    exact fun y => ⟨R y,hr y,(R.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg _))⟩
  have h := Removal.onto T M hb ht hp (d.original_lower σ he hl)
  let U := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2)
  have heq (y : Scalar) : M (U.symm y) = y := U.apply_symm_apply _
  refine ⟨h,U.symm.toContinuousLinearMap,fun f => U.symm_apply_apply _,heq,
    U.symm.toContinuousLinearMap.opNorm_le_bound (by positivity) ?_⟩
  intro y
  have hh := d.original_lower σ he hl (U.symm y)
  rw [heq] at hh
  change ‖U.symm y‖ ≤ _
  rw [← inv_div,← div_eq_inv_mul,le_div_iff₀ hp,mul_comm]
  exact hh

omit hl in
theorem inverse_convergence {C : ℝ} (hc : 0 < C) (hC : ∀ N, ‖d.extension σ N‖ ≤ C)
    (R : Scalar →L[ℂ] Scalar) (hR : ∀ y, M (R y) = y) (y : Scalar) :
    Tendsto (fun n : ℕ+ => Function.invFun (T n) y) atTop (𝓝 (R y)) := by
  have hp := d.strong σ he hc hC (R y)
  rw [hR] at hp
  refine Removal.inverse_limit T hn hp ?_
  filter_upwards [d.finite_inverse σ he hn] with n hh
  exact Function.invFun_eq (hh.1.2 y)

end Curvature.FIO.Branch.Data
