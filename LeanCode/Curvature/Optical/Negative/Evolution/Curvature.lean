import Curvature.Optical.Negative.Evolution.Hessian
import Curvature.Geometry.GeometricCurvature

/-!
# Curvature commutator on the time normal

Lemma 73.4 (`st:mainresultpres:retained-null:lapse`). Compute the
(V,V) entry of the second form evolution directly, using the
commutator for (V,T) applied to T. The derivative of V contributes
once in the bracket and once in the metric product rule.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem delta_pair (p : I × M) :
    f.delta p = -a.metric p (a.smooth.cov f.V a.T p) (f.V p) := by
  have he : ((0:ℝ),(f.V p : ℝ × E).2) = f.V p := Prod.ext (f.phase.horizontal_N p).symm rfl
  rw [delta, f.phase.kappa_apply, he]

theorem q_pair (hp : p ∈ O) :
    f.q p = a.metric p (a.smooth.cov a.T a.T p) (f.V p) :=
  (f.phase.log_lapse_N hp).symm.trans (a.metric_symm p _ _)

theorem V_derivative_T_pair (hp : p ∈ O) (F : Tensor.Field (ℝ × E) (I × M) 0 1) :
    a.metric p (a.smooth.cov f.V a.T p) (f.screen.sharp F p) =
      -f.screen.pair f.kappa F p := by
  rw [f.screen.pair_sharp hp, kappa, Pi.neg_apply, map_neg, LinearMap.neg_apply,
    f.screen.lower_apply, Screen.proj_eq _ (f.screen.sharp_mem hp F), neg_neg]

theorem sharp_derivative_T_pair (hp : p ∈ O) (F : Tensor.Field (ℝ × E) (I × M) 0 1) :
    a.metric p (a.smooth.vectorDerivative a.T p (f.screen.sharp F p)) (f.V p) =
      -f.screen.pair f.kappa F p := by
  let x : (f.screen.fibre p).plane := ⟨_,f.screen.sharp_mem hp F⟩
  have he : ((0:ℝ),(f.V p : ℝ × E).2) = f.V p := Prod.ext (f.phase.horizontal_N p).symm rfl
  rw [f.screen.pair_sharp hp, f.kappa_apply x, Phase.spatial_second_symm,
    a.second_apply, he, f.horizontal x, neg_neg]

theorem acceleration_pair (hp : p ∈ O) (F : Tensor.Field (ℝ × E) (I × M) 0 1) :
    a.metric p (a.smooth.cov a.T a.T p) (f.screen.sharp F p) = f.screen.pair F f.v p := by
  let x : (f.screen.fibre p).plane := ⟨_,f.screen.sharp_mem hp F⟩
  rw [f.screen.pair_symm hp, f.screen.pair_sharp hp, f.v_apply x, Phase.acceleration_T,
    a.metric_apply]
  simp only [zero_mul, mul_zero, zero_add]
  rfl

theorem V_acceleration (hp : p ∈ O) :
    a.metric p (a.smooth.cov f.V (a.smooth.cov a.T a.T) p) (f.V p) =
      (a.lapseValue p)⁻¹ * f.lapseHessian p - f.q p ^ 2 := by
  have he : f.q =ᶠ[𝓝 p] fun q => a.metric q (a.smooth.cov a.T a.T q) (f.V q) :=
    (f.isOpen.eventually_mem hp).mono fun _ hq => f.q_pair hq
  have hh : act f.V f.q p = a.metric p (a.smooth.cov f.V (a.smooth.cov a.T a.T) p) (f.V p) +
      a.metric p (a.smooth.cov a.T a.T p) (a.smooth.cov f.V f.V p) := by
    refine (DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (f.V p)).trans ?_
    exact (a.smooth.isLeviCivitaOn f.isOpen).compatible f.phase.smooth_N
      (a.smooth.cov_smooth f.isOpen a.T_smooth.contMDiffOn a.T_smooth.contMDiffOn)
      f.phase.smooth_N p hp
  have ht : a.metric p (a.smooth.cov a.T a.T p) (a.T p) = 0 := by
    rw [a.metric_symm]
    exact Phase.derivative_T_perp a p _
  rw [f.V_q hp, f.V_derivative_V hp, map_add, map_smul, ht, smul_zero, zero_add,
    f.acceleration_pair hp] at hh
  exact add_right_cancel hh.symm

private theorem mixed_bracket (hp : p ∈ O) :
    a.metric p (a.smooth.cov (mlieBracket A f.V a.T) a.T p) (f.V p) =
      f.delta p ^ 2 + f.screen.normSq f.kappa p - f.q p ^ 2 +
        f.screen.pair f.kappa (f.zeta - f.v) p := by
  have hd : a.metric p (a.smooth.vectorDerivative a.T p (f.V p)) (f.V p) = -f.delta p := by
    rw [f.delta_pair, neg_neg]
    rfl
  have hq : a.metric p (a.smooth.vectorDerivative a.T p (a.T p)) (f.V p) = f.q p :=
    (f.q_pair hp).symm
  rw [SmoothMetric.cov, ← (a.smooth.isLeviCivitaOn f.isOpen).torsion
    f.phase.smooth_N a.T_smooth.contMDiffOn p hp, f.V_derivative_T hp, f.T_derivative_V hp]
  simp only [map_sub, map_smul, map_add, sub_apply, add_apply, smul_apply, smul_eq_mul,
    f.sharp_derivative_T_pair hp, hq, hd, ScreenField.normSq]
  ring

private theorem delta_product (hp : p ∈ O) :
    act a.T f.delta p = -a.metric p (a.smooth.cov a.T (a.smooth.cov f.V a.T) p) (f.V p) +
      f.screen.pair f.kappa (f.zeta - f.v) p := by
  have he : f.delta = -(fun q => a.metric q (a.smooth.cov f.V a.T q) (f.V q)) :=
    funext f.delta_pair
  have ht : a.metric p (a.smooth.cov f.V a.T p) (a.T p) = 0 := by
    rw [a.metric_symm]
    exact Phase.derivative_T_perp a p _
  have hh := (a.smooth.isLeviCivitaOn f.isOpen).compatible a.T_smooth.contMDiffOn
    (a.smooth.cov_smooth f.isOpen f.phase.smooth_N a.T_smooth.contMDiffOn) f.phase.smooth_N p hp
  rw [f.T_derivative_V hp, map_add (a.metric p (a.smooth.cov f.V a.T p)), map_smul,
    ht, smul_zero, zero_add, f.V_derivative_T_pair hp] at hh
  rw [he, act, mvfderiv_neg, neg_apply]
  rw [act] at hh
  rw [hh]
  ring

theorem T_delta (hp : p ∈ O) :
    act a.T f.delta p = f.rho p - (a.lapseValue p)⁻¹ * f.lapseHessian p +
      f.delta p ^ 2 + f.screen.normSq f.kappa p +
      2 * f.screen.pair f.kappa (f.zeta - f.v) p := by
  have he := f.rho_eq p
  rw [a.smooth.lower_mixed, a.smooth.mixed_eq_commutator f.isOpen f.phase.smooth_N
    a.T_smooth.contMDiffOn a.T_smooth.contMDiffOn hp, map_sub, sub_apply, map_sub, sub_apply,
    f.V_acceleration hp, f.mixed_bracket hp] at he
  rw [f.delta_product hp, he]
  ring

end Curvature.Optical.Negative
