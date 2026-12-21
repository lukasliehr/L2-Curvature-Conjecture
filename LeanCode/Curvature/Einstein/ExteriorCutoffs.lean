import Curvature.Einstein.ExteriorCutoffs.Kappa
import Curvature.Einstein.Weights

/-!
# Localized bounded weights

Lemma `st:fd029-6:cutoffs`. No loss occurs on the inner sphere,
where both the exterior factor and its derivative vanish. The
differential of the product is uniformly bounded by seven on the
strict exterior, independently of both truncation parameters.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Weights
open Sobolev (Domain)
open Weighted (weight)

def multiplier (B : ℝ) (L : ℕ) : Domain 3 → ℝ := truncated B * chi L

variable {B B' : ℝ} {L : ℕ} {x : Domain 3}

theorem multiplier_smooth (B : ℝ) (L : ℕ) : ContDiff ℝ 1 (multiplier B L) :=
  ((truncated_smooth B).of_le (by simp)).mul (chi_smooth L)

theorem multiplier_nonneg (B : ℝ) (L : ℕ) (x : Domain 3) : 0 ≤ multiplier B L x :=
  mul_nonneg (truncated_pos B x).le (chi_bounds L x).1

@[simp] theorem multiplier_zero (B : ℝ) : multiplier B 0 = truncated B := by
  ext x
  simp [multiplier]

theorem multiplier_off (B : ℝ) (hx : x ∉ exterior L) : multiplier B L x = 0 := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr fun h => hx (by simp [h])
  rw [multiplier,Pi.mul_apply,chi_inside hL (le_of_not_gt (mt (mem_exterior hL).mpr hx)),mul_zero]

theorem multiplier_bound (hB : 1 ≤ B) (L : ℕ) (x : Domain 3) :
    multiplier B L x ≤ (exterior L).indicator (fun z => min (weight z) B) x := by
  by_cases hx : x ∈ exterior L
  · rw [indicator_of_mem hx]
    exact (mul_le_of_le_one_right (truncated_pos B x).le (chi_bounds L x).2).trans
      (truncated_bounds hB x).2
  rw [indicator_of_notMem hx,multiplier_off B hx]

private theorem weighted_chi_deriv (hB : 1 ≤ B) (hL : 1 ≤ L) (x : Domain 3) :
    truncated B x * ‖fderiv ℝ (chi L) x‖ ≤ 6 := by
  rcases le_total (2*(L:ℝ)) ‖x‖ with hx|hx
  · rw [chi_deriv_outside hL hx,norm_zero,mul_zero]
    norm_num
  have hp : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hpos := zero_lt_one.trans_le hp
  have hw : weight x ≤ 3 * L := by
    apply Real.sqrt_le_iff.mpr
    have hx₂ := (sq_le_sq₀ (norm_nonneg x) (by positivity : 0 ≤ 2*(L:ℝ))).mpr hx
    exact ⟨by positivity,by nlinarith⟩
  have ht := ((truncated_bounds hB x).2.trans (min_le_left _ _)).trans hw
  refine (mul_le_mul ht (chi_deriv hL x) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  norm_num

theorem multiplier_deriv_le (hB : 1 ≤ B) (L : ℕ) (x : Domain 3) :
    ‖fderiv ℝ (multiplier B L) x‖ ≤ 7 := by
  by_cases h : L = 0
  · rw [h,multiplier_zero]
    exact (truncated_deriv hB x).trans (by norm_num)
  have he := ((truncated_smooth B).differentiable (by simp) x).hasFDerivAt.mul
    ((chi_smooth L).differentiable one_ne_zero x).hasFDerivAt
  rw [multiplier,he.fderiv]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (truncated_pos B x).le,
    Real.norm_of_nonneg (chi_bounds L x).1]
  exact (add_le_add (weighted_chi_deriv hB (Nat.one_le_iff_ne_zero.mpr h) x)
    ((mul_le_of_le_one_left (norm_nonneg _) (chi_bounds L x).2).trans (truncated_deriv hB x))).trans
      (by norm_num)

theorem multiplier_deriv (hB : 1 ≤ B) (L : ℕ) (x : Domain 3) :
    ‖fderiv ℝ (multiplier B L) x‖ ≤ (exterior L).indicator (fun _ => (7:ℝ)) x := by
  by_cases hx : x ∈ exterior L
  · rw [indicator_of_mem hx]
    exact multiplier_deriv_le hB L x
  have hm : IsLocalMin (multiplier B L) x := .of_forall fun y =>
    (multiplier_off B hx).le.trans (multiplier_nonneg B L y)
  rw [hm.hasFDerivAt_eq_zero ((multiplier_smooth B L).differentiable one_ne_zero x).hasFDerivAt,
    norm_zero,indicator_of_notMem hx]

theorem multiplier_mono (hB : 1 ≤ B) (h : B ≤ B') (L : ℕ) (x : Domain 3) :
    multiplier B L x ≤ multiplier B' L x :=
  mul_le_mul_of_nonneg_right (truncated_mono hB h x) (chi_bounds L x).1

theorem multiplier_tendsto (L : ℕ) (x : Domain 3) :
    Tendsto (fun B => multiplier B L x) atTop (𝓝 (weight x * chi L x)) :=
  (truncated_tendsto x).mul tendsto_const_nhds

end Curvature.Einstein.Weights
