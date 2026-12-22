import Curvature.Optical.Hodge.Operators.Weak

/-!
# Differentiating along a variable frame direction

Definition `st:hodge:operators`. In chart distributions the expression
`b ∂ₐ u` means `∂ₐ(bu) - (∂ₐ b)u`. Thus scalar differentiation of
compact tests suffices, even for an unbounded smooth frame.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev Sobolev.VectorDistribution

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W]

theorem weakAxisL_smooth (a : Fin 2) {u : X → W} (hu : ContDiff ℝ ∞ u) :
    weakAxisL a (L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable) =
    L1Loc.injection (L1Loc.ofFunction ℂ
      (((hu.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis a))).locallyIntegrable)) := by
  refine Subtype.ext (funext fun φ => ?_)
  rw [L1Loc.injection_ofFunction]
  exact weakAxis_smooth a hu φ

def weightedAxis (a : Fin 2) {b : X → ℝ} (hb : ContDiff ℝ ∞ b) :
    L1Loc 2 ℂ W →ₗ[ℂ] Space 2 ℂ W :=
  (weakAxisL a).comp (multiply hb.continuous (.id ℂ W)) -
    L1Loc.injection.toLinearMap.comp (multiply
      ((hb.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis a))) (.id ℂ W))

theorem weightedAxis_smooth (a : Fin 2) {b : X → ℝ} (hb : ContDiff ℝ ∞ b)
    {u : X → W} (hu : ContDiff ℝ ∞ u) :
    weightedAxis a hb (L1Loc.ofFunction ℂ hu.continuous.locallyIntegrable) =
    L1Loc.injection (L1Loc.ofFunction ℂ
      (hb.continuous.smul ((hu.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := axis a)))).locallyIntegrable) := by
  simp only [weightedAxis,LinearMap.sub_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    multiply_ofFunction _ _ hu.continuous]
  erw [weakAxisL_smooth a (hb.smul hu)]
  rw [← map_sub]
  apply congrArg L1Loc.injection
  apply L1Loc.ext
  refine (L1Loc.repr_sub _ _).trans (EventuallyEq.trans ?_ (L1Loc.repr_ofFunction ℂ _).symm)
  refine ((L1Loc.repr_ofFunction ℂ _).sub (L1Loc.repr_ofFunction ℂ _)).trans ?_
  exact Eventually.of_forall fun x => by
    simp only [Pi.sub_apply,Pi.smul_apply',Function.comp_apply,ContinuousLinearMap.id_apply,
      fderiv_smul (hb.differentiable (by simp) x) (hu.differentiable (by simp) x),
      add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,add_sub_cancel_right]

end Curvature.Optical.Massive
