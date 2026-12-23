import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth dependence of the solution of a linear equation

For `st:a19-massive-shear:differentiation`. Inversion is smooth on the invertible operators, so the
solution of a linear equation inherits the regularity of the operator and of the right side. On the
continuous paths an operator acting at each time is bijective when the operators at each time are
surjective and bounded from below by one constant.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

section Solution

variable {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {O : Set P} {M : P → E →L[ℝ] F} {f : P → F}

/-- The solution of a bijective linear equation depends smoothly on parameters. -/
theorem smooth_solution (hM : ContDiffOn ℝ ∞ M O)
    (hb : ∀ p ∈ O, Function.Bijective (M p)) (hf : ContDiffOn ℝ ∞ f O) :
    ∃ u : P → E, ContDiffOn ℝ ∞ u O ∧ ∀ p ∈ O, M p (u p) = f p := by
  have he (p : P) (hp : p ∈ O) : ∃ e : E ≃L[ℝ] F, (e : E →L[ℝ] F) = M p :=
    ⟨ContinuousLinearEquiv.ofBijective (M p) (LinearMap.ker_eq_bot.mpr (hb p hp).1)
      (LinearMap.range_eq_top.mpr (hb p hp).2),ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  refine ⟨fun p => (M p).inverse (f p),fun p hp => ?_,fun p hp => ?_⟩
  · obtain ⟨e,h⟩ := he p hp
    have h₁ : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E) (M p) :=
      h ▸ contDiffAt_map_inverse e
    exact (h₁.comp_contDiffWithinAt p (hM p hp)).clm_apply (hf p hp)
  · obtain ⟨e,h⟩ := he p hp
    dsimp only
    rw [← h,ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _

end Solution

variable {J E F : Type} [TopologicalSpace J] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {M : C(J,E) →L[ℝ] C(J,F)}
    {T : J → E →L[ℝ] F} {C : ℝ}

/-- Uniform invertibility at each time gives invertibility on continuous paths. -/
theorem path_bijective (hM : ∀ h t, M h t = T t (h t)) (hb : ∀ t e, ‖e‖ ≤ C * ‖T t e‖)
    (hs : ∀ t, Function.Surjective (T t)) : Function.Bijective M := by
  have hc : ∀ t e, ‖e‖ ≤ |C| * ‖T t e‖ := fun t e => (hb t e).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have hi (t : J) : Function.Injective (T t) := by
    refine (injective_iff_map_eq_zero (T t)).mpr fun e he => ?_
    have h := hc t e
    rw [he,norm_zero,mul_zero] at h
    exact norm_le_zero_iff.mp h
  constructor
  · intro h k he
    refine ContinuousMap.ext fun t => hi t ?_
    rw [← hM h t,← hM k t,he]
  · intro f
    choose u hu using fun t => hs t (f t)
    have hcont : Continuous u := by
      refine continuous_iff_continuousAt.mpr fun s => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h₁ : Continuous fun t => T t (u s) :=
        (M (ContinuousMap.const J (u s))).continuous.congr fun t => hM _ t
      have h₂ : Tendsto (fun t => |C| * ‖f t - T t (u s)‖) (𝓝 s) (𝓝 0) := by
        have h₃ := ((f.continuous.sub h₁).tendsto s).norm.const_mul |C|
        rwa [Pi.sub_apply,hu s,sub_self,norm_zero,mul_zero] at h₃
      refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) h₂
      refine (hc t _).trans_eq ?_
      rw [map_sub,hu t]
    exact ⟨⟨u,hcont⟩,ContinuousMap.ext fun t => (hM _ t).trans (hu t)⟩

end Curvature.Optical.MassiveShear.Differentiation
