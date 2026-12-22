import Curvature.Optical.Negative.Evolution.Curvature

/-!
# Transport of the corrected normal derivative

Lemma 73.4 (`st:mainresultpres:retained-null:lapse`). The two
normal derivatives use the same spatial Hessian. It cancels in
Bd + Lν, before commuting L and B on the optical lapse. All scalar
differentiation is local on the given open phase domain.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem normal_derivatives (hp : p ∈ O) :
    act a.T f.delta p = f.rho p - (a.lapseValue p)⁻¹ * f.lapseHessian p +
      f.delta p ^ 2 + f.screenNorm f.kappa p ^ 2 +
      2 * f.screen.pair f.kappa (f.zeta - f.v) p ∧
    act f.V f.q p = (a.lapseValue p)⁻¹ * f.lapseHessian p - f.q p ^ 2 +
      f.screen.pair (f.kappa - f.zeta) f.v p := by
  rw [f.screenNorm_sq hp]
  exact ⟨f.T_delta hp, f.V_q hp⟩

private theorem Bd_Lnu (hp : p ∈ O) :
    act f.B f.d p + act f.L f.nu p = 2 * act a.T f.delta p + 2 * act f.V f.q p := by
  have hd := (f.smooth_delta.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hq := (f.smooth_q.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  simp only [act, show f.d = f.delta - f.q from rfl, nu, mvfderiv_sub hd hq, mvfderiv_add hd hq,
    sub_apply, add_apply, show f.B p = a.T p - f.V p from rfl,
    show f.L p = a.T p + f.V p from rfl, map_sub, map_add]
  ring

theorem lapse_balance (hp : p ∈ O) :
    act f.B f.d p + act f.L f.nu p - 2 * f.d p * f.nu p = 2 * f.rho p + f.quadratic p := by
  rw [f.Bd_Lnu hp, f.T_delta hp, f.V_q hp, f.d_eq, nu, Pi.add_apply, quadratic,
    f.screen.pair_sub_right, f.screen.pair_sub_left, f.screen.pair_add_left]
  ring

theorem smooth_qb : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ f.qb O :=
  (smooth_action a.smooth f.isOpen f.phase.smooth_Lbar f.phase.smooth_b).sub
    (f.phase.smooth_b.mul f.smooth_nu)

private theorem B_Lb (hp : p ∈ O) :
    act f.B (act f.L f.b) p = -f.d p * act f.B f.b p - f.b p * act f.B f.d p := by
  have he : act f.L f.b =ᶠ[𝓝 p] -(f.b * f.d) := by
    filter_upwards [f.isOpen.mem_nhds hp] with x hx
    rw [f.L_b hx, neg_mul]
    rfl
  have hb := (f.phase.smooth_b.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hd := (f.phase.smooth_d.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  refine (DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (f.B p)).trans ?_
  change mvfderiv A (-(f.b * f.d)) p (f.B p) = _
  rw [mvfderiv_neg, neg_apply, mvfderiv_mul hb hd, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, act, act]
  ring

private theorem L_Bb (hp : p ∈ O) :
    act f.L (act f.B f.b) p = f.b p * f.d p * f.nu p - f.b p * act f.B f.d p +
      2 * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP f.b) p := by
  have hc := f.scalar_commutator hp (f.phase.smooth_b.of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
  rw [f.B_Lb hp, f.L_b hp] at hc
  linarith only [hc]

theorem L_qb_expanded (hp : p ∈ O) :
    act f.L f.qb p = -2 * f.b p * f.rho p - f.b p * f.quadratic p +
      2 * f.screen.pair (f.zetaBar - f.zeta) (f.screen.dP f.b) p := by
  have hb := (f.phase.smooth_b.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hn := (f.smooth_nu.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hB := ((smooth_action a.smooth f.isOpen f.phase.smooth_Lbar f.phase.smooth_b).contMDiffAt
    (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)
  have h : act f.L f.qb p = act f.L (act f.B f.b) p -
      (f.b p * act f.L f.nu p + f.nu p * act f.L f.b p) := by
    rw [qb, act, mvfderiv_sub hB (hb.mul hn), sub_apply, mvfderiv_mul hb hn, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rfl
  rw [h, f.L_Bb hp, f.L_b hp]
  linarith only [congrArg (f.b p * ·) (f.lapse_balance hp)]

theorem L_qb (hp : p ∈ O) :
    act f.L f.qb p =
      -2 * f.b p * (f.rho p + f.screen.pair f.zeta (f.zeta + (2 : ℝ) • f.kappaBar) p) := by
  rw [f.L_qb_expanded hp]
  linarith only [f.correction hp]

end Curvature.Optical.Negative
