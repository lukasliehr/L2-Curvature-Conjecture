import Curvature.Einstein.Weights
import Curvature.Sobolev.ThreeSmooth
import Curvature.Analysis.Lorentz.Two.Dyadic

/-!
# Scalar truncations of a Euclidean array

Part 3, Lemma 11.27 (st:x3-011:euclidean-lorentz-sobolev). The
transition profile is arbitrary. It attains an extremum at each
endpoint, so the derivative vanishes there. The truncations are
locally constant near every zero of the array.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Lorentz
open Sobolev (Domain Gradient classicalGradient axis S₃)

structure Profile (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  bounds : ∀ s, φ s ∈ Icc (0:ℝ) 1
  low : ∀ s ≤ 1, φ s = 0
  high : ∀ s ≥ 2, φ s = 1

def slope (φ : ℝ → ℝ) : ℝ := sSup ((fun s => |deriv φ s|) '' Icc (1:ℝ) 2)

abbrev θ := Einstein.Weights.smoothProfile
abbrev Cθ := slope θ

theorem standard_profile : Profile θ :=
  ⟨Einstein.Weights.smoothProfile_smooth,Einstein.Weights.smoothProfile_bounds,
    Einstein.Weights.smoothProfile_zero,Einstein.Weights.smoothProfile_one⟩

namespace Profile
variable {φ : ℝ → ℝ} (H : Profile φ)

include H

theorem finite : BddAbove ((fun s => |deriv φ s|) '' Icc (1:ℝ) 2) :=
  isCompact_Icc.bddAbove_image (H.smooth.continuous_deriv (by simp)).abs.continuousOn

theorem nonneg : 0 ≤ slope φ :=
  (abs_nonneg (deriv φ 1)).trans (le_csSup H.finite ⟨1,by norm_num,rfl⟩)

theorem deriv_zero {s : ℝ} (hs : s ∉ Ioo (1:ℝ) 2) : deriv φ s = 0 := by
  rcases not_and_or.mp hs with hl|hu
  · have hm : IsLocalMin φ s := .of_forall fun y =>
      (H.low s (le_of_not_gt hl)).le.trans (H.bounds y).1
    exact hm.deriv_eq_zero
  · have hm : IsLocalMax φ s := .of_forall fun y =>
      (H.bounds y).2.trans (H.high s (le_of_not_gt hu)).ge
    exact hm.deriv_eq_zero

theorem deriv_bound (s : ℝ) : |deriv φ s| ≤ slope φ := by
  by_cases hs : s ∈ Ioo (1:ℝ) 2
  · exact le_csSup H.finite ⟨s,Ioo_subset_Icc_self hs,rfl⟩
  rw [H.deriv_zero hs,abs_zero]
  exact H.nonneg

end Profile

theorem Cθ_nonneg : 0 ≤ Cθ := standard_profile.nonneg

theorem Cθ_eq : Cθ = Einstein.Weights.profileBound := by
  apply le_antisymm
  · exact csSup_le ⟨_,1,by norm_num,rfl⟩ fun _ h => by
      obtain ⟨s,_,rfl⟩ := h
      exact Einstein.Weights.smoothProfile_deriv _
  · exact csSup_le (range_nonempty _) (forall_mem_range.mpr standard_profile.deriv_bound)

def truncate {E : Type*} [Norm E] (φ : ℝ → ℝ) (a : ℝ) (v : Domain 3 → E)
    (x : Domain 3) := a * φ (a⁻¹ * ‖v x‖)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Domain 3 → E} {a : ℝ} {x : Domain 3} {φ : ℝ → ℝ}

namespace Profile
variable (H : Profile φ)

include H

omit [InnerProductSpace ℝ E] in
theorem truncate_low (ha : 0 < a) (hx : ‖v x‖ ≤ a) : truncate φ a v x = 0 := by
  rw [truncate,H.low _ ((inv_mul_le_iff₀ ha).mpr (by rwa [mul_one])),mul_zero]

omit [InnerProductSpace ℝ E] in
theorem truncate_high (ha : 0 < a) (hx : 2*a ≤ ‖v x‖) : truncate φ a v x = a := by
  rw [truncate,H.high _ ((le_inv_mul_iff₀ ha).mpr (by rwa [mul_comm])),mul_one]

omit [InnerProductSpace ℝ E] in
theorem truncate_compact (a : ℝ) (hv : HasCompactSupport v) :
    HasCompactSupport (truncate φ a v) :=
  hv.comp_left (g := fun w => a * φ (a⁻¹ * ‖w‖)) (by simp [H.low 0 zero_le_one])

omit [InnerProductSpace ℝ E] in
theorem locally_zero (ha : 0 < a) (hv : Continuous v) (hx : v x = 0) :
    truncate φ a v =ᶠ[𝓝 x] fun _ => 0 := by
  have hh : ‖v x‖ < a := by rwa [hx,norm_zero]
  filter_upwards [hv.norm.continuousAt.eventually (gt_mem_nhds hh)] with y hy
  exact H.truncate_low ha hy.le

theorem regular {k : ℕ∞ω} (hk : k ≤ (∞ : ℕ∞ω)) (ha : 0 < a) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (truncate φ a v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : v x = 0
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (H.locally_zero ha hv.continuous hx)
  exact contDiffAt_const.mul ((H.smooth.of_le hk).contDiffAt.comp x
    (contDiffAt_const.mul (hv.contDiffAt.norm ℝ hx)))

theorem derivative (ha : 0 < a) (hv : ContDiff ℝ 1 v) (hx : v x ≠ 0) :
    fderiv ℝ (truncate φ a v) x =
      deriv φ (a⁻¹ * ‖v x‖) •
        (fderiv ℝ (fun w : E => ‖w‖) (v x)).comp (fderiv ℝ v x) := by
  have hn := ((differentiableAt_id.norm ℝ hx).hasFDerivAt.comp x
    (hv.differentiable one_ne_zero x).hasFDerivAt).const_mul a⁻¹
  have hd := (((H.smooth.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hn).const_mul a)
  change fderiv ℝ (fun y => a * (φ ∘ fun z => a⁻¹ * ‖v z‖) y) x = _
  erw [hd.fderiv,smul_smul,smul_smul,mul_comm a,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]
  rfl

end Profile
end Curvature.Lorentz
