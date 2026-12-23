import Curvature.Aggregation.Caps
import Curvature.Strategy.Provisional.Preparation

/-!
# The choices of the signed prefixes

Definition `st:zp-s136:signed-prefix`, the part fixed before every prefix. One record keeps the
extension and cap preparation, the comparison `K ≥ 1`, the radii `R₀ ≥ 1` and `R₁ > 2R₀` with
`R = 2R₁` dyadic, the output cutoff `χ₀`, an input cutoff in the same normal labels and the
constants of the cap systems. The preparation contains the joint annulus witnesses, the cutoff and
the threshold `η₁`, the profiles, the gluing cutoff, `C_p ≥ √2 C_data` and one improvement witness.
-/

open Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation

open Angular (Space)
open Initial.Annulus (CutoffInput Parameters)
open Strategy.Provisional (Preparation)

/-- An input cutoff for `χ₀`, a smooth function equal to one on a neighbourhood of `supp χ₀` and
supported in the ball of radius `r`. -/
structure IsInputCutoff (χ₀ ϑ : Space → ℝ) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ϑ
  near : ∀ᶠ x in 𝓝ˢ (tsupport χ₀), ϑ x = 1
  support : tsupport ϑ ⊆ closedBall 0 r

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-- The choices of Definition `st:zp-s136:signed-prefix` which precede all prefixes. The radius of
the output cutoff is `R = 2R₁`. -/
structure PrefixChoices (p : Parameters A) where
  preparation : Preparation p
  K : ℝ
  one_le_K : 1 ≤ K
  R₀ : ℝ
  R₁ : ℝ
  one_le_R₀ : 1 ≤ R₀
  lt_R₁ : 2 * R₀ < R₁
  dyadic : ∃ m : ℕ, 2 * R₁ = 2 ^ m
  χ₀ : Space → ℝ
  smooth : ContDiff ℝ ∞ χ₀
  range : ∀ x, χ₀ x ∈ Icc (0:ℝ) 1
  one : ∀ x, ‖x‖ ≤ 2 * R₁ → χ₀ x = 1
  zero : ∀ x, 2 * (2 * R₁) ≤ ‖x‖ → χ₀ x = 0
  ϑ : Space → ℝ
  radius : ℝ
  larger : 2 * (2 * R₁) < radius
  input : IsInputCutoff χ₀ ϑ radius
  caps : CapConstants

namespace PrefixChoices

variable {p : Parameters A} (C : PrefixChoices p)

/-- The dyadic radius `R = 2R₁`. -/
def R : ℝ := 2 * C.R₁

theorem four_lt_R : 4 < C.R := by
  have h1 := C.one_le_R₀
  have h2 := C.lt_R₁
  change 4 < 2 * C.R₁
  linarith

theorem R_pos : 0 < C.R := by linarith [C.four_lt_R]

theorem tsupport_subset : tsupport C.χ₀ ⊆ closedBall 0 (2 * C.R) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hx (C.zero x (not_le.mp h).le)

/-- The output cutoff has compact support. -/
theorem compact : HasCompactSupport C.χ₀ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) C.tsupport_subset

/-- A bound of the coordinate derivative of the output cutoff. -/
theorem exists_slope : ∃ B, 1 ≤ B ∧ ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (C.compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (C.smooth.continuous_fderiv (by simp))
  exact ⟨max 1 B,le_max_left _ _,fun x => (hB x).trans (le_max_right _ _)⟩

/-- The bound `max(1,sup|∂χ₀|)`, chosen with the output cutoff. -/
def slope : ℝ := C.exists_slope.choose

theorem one_le_slope : 1 ≤ C.slope := C.exists_slope.choose_spec.1

theorem slope_le (x : Space) : ‖fderiv ℝ C.χ₀ x‖ ≤ C.slope := C.exists_slope.choose_spec.2 x

/-- The input cutoff is one where the output cutoff or one of its derivatives is not zero. -/
theorem input_mul (x : Space) : C.ϑ x * C.χ₀ x = C.χ₀ x ∧
    C.ϑ x • fderiv ℝ C.χ₀ x = fderiv ℝ C.χ₀ x := by
  by_cases hx : x ∈ tsupport C.χ₀
  · have h := C.input.near.self_of_nhdsSet x hx
    exact ⟨by rw [h,one_mul],by rw [h,one_smul]⟩
  · have h1 : C.χ₀ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h2 : fderiv ℝ C.χ₀ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
    exact ⟨by rw [h1,mul_zero],by rw [h2,smul_zero]⟩

end PrefixChoices

/-- The choices exist for every preparation, comparison constant, inner radius and all cap
constants. -/
theorem exists_prefixChoices {p : Parameters A} (P : Preparation p) {K r : ℝ} (hK : 1 ≤ K)
    (hr : 1 ≤ r) (κ : CapConstants) : ∃ C : PrefixChoices p,
      C.preparation = P ∧ C.K = K ∧ C.R₀ = r ∧ C.caps = κ := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (4*r) (one_lt_two : (1:ℝ) < 2)
  have h0 : (0:ℝ) < 2^m := by positivity
  let f : ContDiffBump (0:Space) := ⟨2^m,2*2^m,h0,by linarith⟩
  let g : ContDiffBump (0:Space) := ⟨3*2^m,4*2^m,by linarith,by linarith⟩
  have hR : 2 * ((2:ℝ)^m/2) = 2^m := by ring
  have hf : tsupport f = closedBall 0 (2*2^m) := f.tsupport_eq
  refine ⟨⟨P,K,hK,r,2^m/2,hr,by linarith,⟨m,hR⟩,f,f.contDiff,fun x => ⟨f.nonneg,f.le_one⟩,
    fun x hx => f.one_of_mem_closedBall ?_,fun x hx => f.zero_of_le_dist ?_,g,4*2^m,
    by rw [hR]; linarith,⟨g.contDiff,?_,g.tsupport_eq.le⟩,κ⟩,rfl,rfl,rfl,rfl⟩
  · rw [hR] at hx
    exact mem_closedBall_zero_iff.mpr hx
  · rw [hR] at hx
    rw [dist_zero_right]
    exact hx
  · have hs : ball (0:Space) (3*2^m) ∈ 𝓝ˢ (tsupport f) := by
      refine isOpen_ball.mem_nhdsSet.mpr ?_
      rw [hf]
      exact closedBall_subset_ball (by linarith)
    filter_upwards [hs] with x hx
    exact g.one_of_mem_closedBall (ball_subset_closedBall hx)

end Curvature.Aggregation
