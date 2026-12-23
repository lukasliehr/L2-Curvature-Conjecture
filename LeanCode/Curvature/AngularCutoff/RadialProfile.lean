import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial cutoff profile

Lemma `st:fd118-1:radial`. The profile `ψ_{a,c}(x) = smoothTransition((c-|x|)/(c-a))` is one near
the origin, where the length is not differentiable, and it is locally constant off the closed
transition annulus. Its first two derivatives are continuous and vanish outside a ball, hence they
are bounded by a constant which depends only on `a` and `c`. The statements hold in every
finite-dimensional Euclidean space.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.AngularCutoff.RadialProfile

variable {V : Type*} [NormedAddCommGroup V] {a c : ℝ} {x : V}

/-- The radial profile `ψ_{a,c}`. -/
def profile (a c : ℝ) (x : V) : ℝ := Real.smoothTransition ((c - ‖x‖) / (c - a))

theorem profile_mem (a c : ℝ) (x : V) : profile a c x ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem profile_one (hac : a < c) (hx : ‖x‖ ≤ a) : profile a c x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hac)).mpr (by linarith))

theorem profile_zero (hac : a < c) (hx : c ≤ ‖x‖) : profile a c x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hac).le)

/-- Off the closed transition annulus the profile is locally constant. -/
theorem locally_constant (hac : a < c) (hx : ¬(a ≤ ‖x‖ ∧ ‖x‖ ≤ c)) :
    ∃ k : ℝ, profile a c =ᶠ[𝓝 x] fun _ => k := by
  rcases not_and_or.mp hx with h | h
  · exact ⟨1,(continuous_norm.continuousAt.eventually (gt_mem_nhds (not_le.mp h))).mono
      fun _ hy => profile_one hac (le_of_lt hy)⟩
  · exact ⟨0,(continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.mp h))).mono
      fun _ hy => profile_zero hac (le_of_lt hy)⟩

variable [InnerProductSpace ℝ V]

theorem profile_smooth (ha : 0 < a) (hac : a < c) : ContDiff ℝ ∞ (profile a c : V → ℝ) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ c
  · have h₀ : x ≠ 0 := norm_pos_iff.mp (ha.trans_le hx.1)
    exact Real.smoothTransition.contDiffAt.comp x
      ((contDiffAt_const.sub (contDiffAt_norm ℝ h₀)).div_const _)
  · obtain ⟨k,hk⟩ := locally_constant hac hx
    exact contDiffAt_const.congr_of_eventuallyEq hk

/-- The derivatives of every positive order are supported in the closed transition annulus. -/
theorem derivative_support (hac : a < c) {n : ℕ} (hn : n ≠ 0) :
    Function.support (iteratedFDeriv ℝ n (profile a c : V → ℝ)) ⊆
      {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ c} := by
  intro x hx
  by_contra h
  obtain ⟨k,hk⟩ := locally_constant hac h
  refine hx ?_
  rw [(hk.iteratedFDeriv ℝ n).eq_of_nhds,iteratedFDeriv_const_of_ne hn]
  rfl

theorem first_support (hac : a < c) (hx : ¬(a ≤ ‖x‖ ∧ ‖x‖ ≤ c)) :
    fderiv ℝ (profile a c) x = 0 ∧ fderiv ℝ (fderiv ℝ (profile a c)) x = 0 := by
  obtain ⟨k,hk⟩ := locally_constant hac hx
  have h : fderiv ℝ (profile a c) =ᶠ[𝓝 x] fun _ => 0 :=
    hk.fderiv.trans (.of_forall fun _ => fderiv_const_apply k)
  exact ⟨h.eq_of_nhds,h.fderiv_eq.trans (fderiv_const_apply _)⟩

/-- The first two derivatives are bounded on the compact ball and vanish outside it. -/
theorem derivative_bounds [FiniteDimensional ℝ V] (ha : 0 < a) (hac : a < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : V, ‖fderiv ℝ (profile a c) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (profile a c)) x‖ ≤ C := by
  have hs : ContDiff ℝ ∞ (profile a c : V → ℝ) := profile_smooth ha hac
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ (profile a c : V → ℝ)) := hs.fderiv_right (by simp)
  have c₁ : Continuous fun x : V => ‖fderiv ℝ (profile a c) x‖ := h₁.continuous.norm
  have c₂ : Continuous fun x : V => ‖fderiv ℝ (fderiv ℝ (profile a c)) x‖ :=
    (h₁.continuous_fderiv (by simp)).norm
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:V) c).exists_bound_of_continuousOn
    (c₁.add c₂).continuousOn
  have h (x : V) :
      ‖fderiv ℝ (profile a c) x‖ + ‖fderiv ℝ (fderiv ℝ (profile a c)) x‖ ≤ max C 0 := by
    by_cases hx : ‖x‖ ≤ c
    · exact ((le_abs_self _).trans (hC x (mem_closedBall_zero_iff.mpr hx))).trans
        (le_max_left _ _)
    · obtain ⟨h₀,h₀'⟩ := first_support (x := x) hac fun h => hx h.2
      rw [h₀,h₀',ContinuousLinearMap.opNorm_zero,ContinuousLinearMap.opNorm_zero,add_zero]
      exact le_max_right _ _
  refine ⟨max C 0,le_max_right _ _,fun x => ?_⟩
  have n₁ : 0 ≤ ‖fderiv ℝ (profile a c) x‖ := ContinuousLinearMap.opNorm_nonneg _
  have n₂ : 0 ≤ ‖fderiv ℝ (fderiv ℝ (profile a c)) x‖ := ContinuousLinearMap.opNorm_nonneg _
  exact ⟨by linarith [h x],by linarith [h x]⟩

/-- The radial cutoff profile: smoothness, range, plateaux, the supports of the first two
derivatives and their bounds. The operator norms dominate all Cartesian derivatives. -/
theorem radial_profile [FiniteDimensional ℝ V] (ha : 0 < a) (hac : a < c) :
    ContDiff ℝ ∞ (profile a c : V → ℝ) ∧ (∀ x : V, profile a c x ∈ Icc (0:ℝ) 1) ∧
    (∀ x : V, ‖x‖ ≤ a → profile a c x = 1) ∧ (∀ x : V, c ≤ ‖x‖ → profile a c x = 0) ∧
    (∀ x : V, ¬(a ≤ ‖x‖ ∧ ‖x‖ ≤ c) →
      fderiv ℝ (profile a c) x = 0 ∧ fderiv ℝ (fderiv ℝ (profile a c)) x = 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : V, ‖fderiv ℝ (profile a c) x‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (profile a c)) x‖ ≤ C :=
  ⟨profile_smooth ha hac,profile_mem a c,fun _ hx => profile_one hac hx,
    fun _ hx => profile_zero hac hx,fun _ hx => first_support hac hx,derivative_bounds ha hac⟩

end Curvature.AngularCutoff.RadialProfile
