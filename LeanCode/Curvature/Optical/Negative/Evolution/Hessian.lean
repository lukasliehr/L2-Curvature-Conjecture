import Curvature.Optical.Negative.Evolution.Algebra

/-!
# Spatial Hessian of the lapse in the optical direction

Lemma 73.4 (`st:mainresultpres:retained-null:lapse`). Differentiate
Vn = nq as a scalar equality, and subtract the derivative of the
second slot on the actual Riemannian leaf. This uses the tangential
projection of D_V V, so there is no transverse derivative of n in the
spatial Hessian.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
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
local notation "S" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

/-- Both slots are the spatial component of V. -/
def lapseHessian (p : I × M) : ℝ :=
  let v : TangentSpace S p.2 := (f.V p : ℝ × E).2
  let h := (a.riemannian p.1 p.1.property).toSmoothMetric
  Tensor.scalarEquiv _ (Tensor.insert 0 v (Tensor.insert 0 v
    (Tensor.hessian (finBasis ℝ E) h (fun x => a.lapseValue (p.1,x)) p.2)))

theorem dn (a : Data (E := E) I M) (p : I × M) (x : TangentSpace A p) :
    mvfderiv A a.lapseValue p x =
      a.lapseValue p * mvfderiv A (Real.log ∘ a.lapseValue) p x := by
  have H := (Real.hasDerivAt_log (a.lapse_pos p).ne').hasFDerivAt
  have he := mfderiv_comp_apply p H.differentiableAt.mdifferentiableAt
    (a.lapse_smooth.mdifferentiable (by simp) p) x
  rw [mfderiv_eq_fderiv, H.fderiv] at he
  have hn : mvfderiv A (Real.log ∘ a.lapseValue) p x =
      (a.lapseValue p)⁻¹ * mvfderiv A a.lapseValue p x :=
    he.trans (mul_comm (mvfderiv A a.lapseValue p x) (a.lapseValue p)⁻¹)
  rw [hn, mul_inv_cancel_left₀ (a.lapse_pos p).ne']

theorem Vn : act f.V a.lapseValue = a.lapseValue * f.q :=
  funext fun p => dn a p (f.V p)

theorem V_Vn (hp : p ∈ O) :
    act f.V (act f.V a.lapseValue) p =
      a.lapseValue p * (act f.V f.q p + f.q p ^ 2) := by
  have h : mvfderiv A a.lapseValue p (f.V p) = a.lapseValue p * f.q p := dn a p _
  rw [f.Vn, act, mvfderiv_mul (a.lapse_smooth.mdifferentiable (by simp) p)
    ((f.smooth_q.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, h, act]
  ring

theorem leaf_action (hp : p ∈ O) {u : I × M → ℝ} (hu : ContMDiffOn A 𝓘(ℝ,ℝ) ∞ u O) :
    act (f.phase.leafN p.1) (fun x => u (p.1,x)) p.2 = act f.V u p := by
  have he := mfderiv_comp_apply p.2
    ((hu.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
    ((leaf_smooth p.1).mdifferentiable (by simp) p.2) (f.phase.leafN p.1 p.2)
  rw [leaf_deriv, ← f.phase.leafN_eq hp] at he
  exact he

private theorem slot_correction (hp : p ∈ O) :
    let v := f.phase.leafN p.1
    let h := (a.riemannian p.1 p.1.property).toSmoothMetric
    act (h.cov v v) (fun x => a.lapseValue (p.1,x)) p.2 =
      a.lapseValue p * f.screen.pair (f.kappa - f.zeta) f.v p := by
  intro v h
  have he := mfderiv_comp_apply p.2 (a.lapse_smooth.mdifferentiable (by simp) p)
    ((leaf_smooth p.1).mdifferentiable (by simp) p.2) (h.cov v v p.2)
  rw [leaf_deriv, f.leaf_derivative_V hp] at he
  have hd : mvfderiv A (Real.log ∘ a.lapseValue) p (f.screen.sharp (f.kappa - f.zeta) p) =
      f.screen.pair (f.kappa - f.zeta) f.v p := by
    rw [f.screen.pair_symm hp, f.screen.pair_sharp hp, Negative.v, f.screen.dP_apply,
      Screen.proj_eq _ (f.screen.sharp_mem hp _)]
  exact he.trans ((dn a p _).trans (congrArg (a.lapseValue p * ·) hd))

theorem lapseHessian_eq (hp : p ∈ O) :
    f.lapseHessian p = act f.V (act f.V a.lapseValue) p -
      a.lapseValue p * f.screen.pair (f.kappa - f.zeta) f.v p := by
  let j := fun x : M => (p.1,x)
  let W := j ⁻¹' O
  let v := f.phase.leafN p.1
  let h := (a.riemannian p.1 p.1.property).toSmoothMetric
  have ho : IsOpen W := f.isOpen.preimage (leaf_smooth (E := E) (M := M) p.1).continuous
  have hx : p.2 ∈ W := hp
  have hn : ContMDiff S 𝓘(ℝ,ℝ) ∞ (a.lapseValue ∘ j) := a.lapse_smooth.comp (leaf_smooth p.1)
  have he : act v (a.lapseValue ∘ j) =ᶠ[𝓝 p.2] (act f.V a.lapseValue) ∘ j :=
    (ho.eventually_mem hx).mono fun x h =>
      f.leaf_action (p := (p.1,x)) h a.lapse_smooth.contMDiffOn
  have hi : act v (act v (a.lapseValue ∘ j)) p.2 = act f.V (act f.V a.lapseValue) p := by
    refine (DFunLike.congr_fun (he.mfderiv_eq (I := S) (I' := 𝓘(ℝ,ℝ))) (v p.2)).trans ?_
    exact f.leaf_action hp (smooth_action a.smooth f.isOpen f.phase.smooth_N
      a.lapse_smooth.contMDiffOn)
  have hv : (f.V p : ℝ × E).2 = v p.2 := congrArg Prod.snd (f.phase.leafN_eq hp)
  rw [lapseHessian, hv]
  change Tensor.scalarEquiv _ (Tensor.insert 0 (v p.2) (Tensor.insert 0 (v p.2)
    (Tensor.hessian (finBasis ℝ E) h (a.lapseValue ∘ j) p.2))) = _
  rw [Tensor.hessian_apply _ h ho hx hn.contMDiffOn v (f.phase.smooth_leafN p.1), hi]
  exact congrArg (_ - ·) (f.slot_correction hp)

theorem V_q (hp : p ∈ O) :
    act f.V f.q p = (a.lapseValue p)⁻¹ * f.lapseHessian p - f.q p ^ 2 +
      f.screen.pair (f.kappa - f.zeta) f.v p := by
  rw [f.lapseHessian_eq hp, f.V_Vn hp, ← mul_sub, inv_mul_cancel_left₀ (a.lapse_pos p).ne']
  ring

end Curvature.Optical.Negative
