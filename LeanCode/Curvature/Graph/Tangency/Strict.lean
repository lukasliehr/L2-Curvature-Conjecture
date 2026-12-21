import Curvature.Graph.Tangency.Touch

/-!
# Strict comparison on the compact shell

Minimize the radial quadratic form directly on the shell. Its
argument never vanishes there. A uniform upper trace bound then
gives a single exponential parameter dominating the first-order
and zeroth-order errors.

See `sc:graph:tangency`.
-/

open Filter Set Metric
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Graph.Tangency

open RicciCoordinates (Mat)

private theorem strict_scalar {a m K ρ B Q T s : ℝ} (ha : 1 < a) (hk : 0 ≤ K)
    (ht : T ≤ B) (hq : m ≤ Q) (hs : s ≤ ρ) (hh : K + 2*K*ρ + 2*B < a * (4*m)) :
    K * (1 + 2*a*s) < 4*a^2*Q - 2*a*T := by
  have ha' : 0 < a := by linarith
  nlinarith [mul_lt_mul_of_pos_left hh ha',mul_le_mul_of_nonneg_left ht ha'.le,
    mul_le_mul_of_nonneg_left hq (sq_nonneg a),mul_le_mul_of_nonneg_left hs (mul_nonneg ha'.le hk),mul_le_mul_of_nonneg_left ha.le hk]

theorem strict_barrier {K ρ : ℝ} {z : X} {A : X → Mat 3} (hk : 0 ≤ K)
    (hr : 0 < ρ) (hne : (shell z ρ).Nonempty) (ha : ContinuousOn A (shell z ρ))
    (hp : ∀ x ∈ shell z ρ, (A x).PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ shell z ρ,
      K * (barrier a z x + ‖fderiv ℝ (barrier a z) x‖) <
        contraction (A x) (barrier a z) x := by
  have hc := shell_compact z ρ
  have he (i j : Fin 3) : ContinuousOn (fun x => A x i j) (shell z ρ) :=
    (continuous_id.matrix_elem i j).comp_continuousOn ha
  have hv (i : Fin 3) : Continuous (fun x : X => (x-z) i) :=
    (EuclideanSpace.proj i : X →L[ℝ] ℝ).continuous.comp (continuous_id.sub continuous_const)
  have hq : ContinuousOn (fun x => quad (A x) (x-z)) (shell z ρ) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((he i j).mul (hv i).continuousOn).mul (hv j).continuousOn
  have ht : ContinuousOn (fun x => tr (A x)) (shell z ρ) :=
    continuousOn_finsetSum _ fun i _ => he i i
  obtain ⟨u,hu,hmin⟩ := hc.exists_isMinOn hne hq
  obtain ⟨v,_,hmax⟩ := hc.exists_isMaxOn hne ht
  let m := quad (A u) (u-z)
  let B := tr (A v)
  have hm : 0 < m := quad_pos (hp _ hu) (sub_ne_zero.mpr (by
    rintro rfl
    exact hu.2 (mem_ball_self (by positivity))))
  obtain ⟨a,ha⟩ := exists_gt (max 1 ((K + 2*K*ρ + 2*B) / (4*m)))
  obtain ⟨ha',ha''⟩ := max_lt_iff.mp ha
  have h₀ : 0 < a := zero_lt_one.trans ha'
  refine ⟨a,h₀,fun x hx => ?_⟩
  have hs : ‖x-z‖ ≤ ρ := by rw [← dist_eq_norm]; exact mem_closedBall.mp hx.1
  have hh := strict_scalar ha' hk (hmax hx) (hmin hx) hs
    ((div_lt_iff₀ (by positivity : 0 < 4*m)).mp ha'')
  rw [barrier_contraction]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add_right (barrier_norm h₀ z x) _) hk) ?_
  rw [show K * (barrier a z x + 2*a*barrier a z x*‖x-z‖) =
    barrier a z x * (K * (1 + 2*a*‖x-z‖)) by ring]
  exact mul_lt_mul_of_pos_left hh (barrier_pos _ _ _)

end Curvature.Graph.Tangency
