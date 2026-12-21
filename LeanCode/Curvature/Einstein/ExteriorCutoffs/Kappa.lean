import Curvature.Einstein.ExteriorCutoffs.Profile

/-!
# Exterior cutoffs and their compact complements

For `st:fd029-6:cutoffs` use the constant one as the exterior cutoff
of index zero. For positive radii the differential vanishes on the
two closed plateaus, including both joining spheres.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Einstein.Weights
open Sobolev (Domain)

def exterior (L : ℕ) : Set (Domain 3) :=
  if L = 0 then univ else {x | (L : ℝ) < ‖x‖}

def chi (L : ℕ) : Domain 3 → ℝ :=
  if L = 0 then fun _ => 1 else radial theta L

def kappa (R : ℕ) (x : Domain 3) : ℝ := 1 - chi R x

variable {R S : ℕ} {x : Domain 3}

@[simp] theorem chi_zero (x : Domain 3) : chi 0 x = 1 := rfl
@[simp] theorem exterior_zero : exterior 0 = univ := rfl

theorem exterior_open (R : ℕ) : IsOpen (exterior R) := by
  by_cases h : R = 0
  · rw [h,exterior_zero]
    exact isOpen_univ
  rw [exterior,if_neg h]
  exact isOpen_lt continuous_const continuous_norm

theorem mem_exterior (hR : 1 ≤ R) : x ∈ exterior R ↔ (R : ℝ) < ‖x‖ := by
  rw [exterior,if_neg (by omega : R ≠ 0)]
  rfl

theorem chi_smooth (R : ℕ) : ContDiff ℝ 1 (chi R) := by
  by_cases h : R = 0
  · simp only [h,chi,if_true]
    exact contDiff_const
  rw [chi,if_neg h]
  exact radial_regular theta_smooth theta_zero (by positivity)

theorem chi_bounds (R : ℕ) (x : Domain 3) : chi R x ∈ Icc (0:ℝ) 1 := by
  by_cases h : R = 0
  · rw [h,chi_zero]
    exact ⟨zero_le_one,le_rfl⟩
  rw [chi,if_neg h]
  exact theta_bounds _

theorem chi_inside (hR : 1 ≤ R) (hx : ‖x‖ ≤ (R:ℝ)) : chi R x = 0 := by
  rw [chi,if_neg (by omega : R ≠ 0)]
  exact radial_zero theta_zero (by exact_mod_cast hR : 0 < (R:ℝ)) hx

theorem chi_outside (hR : 1 ≤ R) (hx : 2*(R:ℝ) ≤ ‖x‖) : chi R x = 1 := by
  rw [chi,if_neg (by omega : R ≠ 0)]
  exact radial_one theta_one (by exact_mod_cast hR : 0 < (R:ℝ)) hx

theorem chi_deriv (hR : 1 ≤ R) (x : Domain 3) :
    ‖fderiv ℝ (chi R) x‖ ≤ 2/(R:ℝ) := by
  rw [chi,if_neg (by omega : R ≠ 0)]
  exact radial_deriv (theta_smooth.differentiable one_ne_zero) theta_zero theta_deriv
    (by exact_mod_cast hR : 0 < (R:ℝ)) x

theorem chi_deriv_inside (hR : 1 ≤ R) (hx : ‖x‖ ≤ (R:ℝ)) : fderiv ℝ (chi R) x = 0 := by
  have hm : IsLocalMin (chi R) x := .of_forall fun y =>
    (chi_inside hR hx).le.trans (chi_bounds R y).1
  exact hm.hasFDerivAt_eq_zero ((chi_smooth R).differentiable one_ne_zero x).hasFDerivAt

theorem chi_deriv_outside (hR : 1 ≤ R) (hx : 2*(R:ℝ) ≤ ‖x‖) : fderiv ℝ (chi R) x = 0 := by
  have hm : IsLocalMax (chi R) x := .of_forall fun y =>
    (chi_bounds R y).2.trans (chi_outside hR hx).ge
  exact hm.hasFDerivAt_eq_zero ((chi_smooth R).differentiable one_ne_zero x).hasFDerivAt

theorem kappa_smooth (_hR : 1 ≤ R) : ContDiff ℝ 1 (kappa R) :=
  contDiff_const.sub (chi_smooth R)

theorem kappa_bounds (_hR : 1 ≤ R) (x : Domain 3) : kappa R x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (chi_bounds R x).2,sub_le_self _ (chi_bounds R x).1⟩

theorem kappa_support (hR : 1 ≤ R) :
    tsupport (kappa R) ⊆ closedBall (0 : Domain 3) (2 * R) := by
  apply closure_minimal _ isClosed_closedBall
  refine Function.support_subset_iff'.mpr fun x hx => ?_
  have hl : 2 * (R:ℝ) ≤ ‖x‖ := le_of_not_ge (by simpa [mem_closedBall] using hx)
  rw [kappa,chi_outside hR hl,sub_self]

theorem kappa_deriv (hR : 1 ≤ R) (x : Domain 3) : ‖fderiv ℝ (kappa R) x‖ ≤ 2/(R:ℝ) := by
  have hd : fderiv ℝ (kappa R) x = -fderiv ℝ (chi R) x :=
    (((chi_smooth R).differentiable one_ne_zero x).hasFDerivAt.const_sub (1:ℝ)).fderiv
  rw [hd,norm_neg]
  exact chi_deriv hR x

theorem kappa_mono (hR : 1 ≤ R) (h : R ≤ S) (x : Domain 3) : kappa R x ≤ kappa S x := by
  apply sub_le_sub_left
  rw [chi,chi,if_neg (by omega : R ≠ 0),if_neg (by omega : S ≠ 0)]
  exact theta_mono (div_le_div_of_nonneg_left (norm_nonneg _)
    (by exact_mod_cast hR : 0 < (R:ℝ)) (by exact_mod_cast h))

theorem kappa_tendsto (x : Domain 3) : Tendsto (fun n => kappa n x) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖x‖)] with n hn hx
  rw [kappa,chi_inside hn hx,sub_zero]

end Curvature.Einstein.Weights
