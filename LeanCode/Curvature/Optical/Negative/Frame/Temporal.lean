import Curvature.Optical.Negative.Frame.Normal

/-!
# The screen part of the time derivative of L

Lemma 73.3 (`st:mainresultpres:retained-null:frame`). Apply Hessian
symmetry to the same phase u = −U in the two directions T and X.
In the derivative along X the lapse factor contributes d(log b),
whereas in the derivative along T its coefficient vanishes.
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

theorem log_b_derivative (hp : p ∈ O) (x : TangentSpace A p) :
    mvfderiv A (Real.log ∘ f.b) p x = (f.b p)⁻¹ * mvfderiv A f.b p x := by
  have H := (Real.hasDerivAt_log (f.phase.positive_b hp).ne').hasFDerivAt
  have he := mfderiv_comp_apply p H.differentiableAt.mdifferentiableAt
    ((f.phase.smooth_b.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)) x
  rw [mfderiv_eq_fderiv, H.fderiv] at he
  exact he.trans (mul_comm (mvfderiv A f.b p x) (f.b p)⁻¹)

private theorem pair_derivative_L (hp : p ∈ O) (x y : TangentSpace A p) :
    a.metric p (a.smooth.vectorDerivative f.L p x) y =
      (-mvfderiv A f.b p x) * mvfderiv A f.phase.u p y -
      f.b p * a.metric p (a.smooth.vectorDerivative (gradient A a.metric f.phase.u) p x) y := by
  let X : TangentField (ℝ × E) (I × M) := fun _ => (x : ℝ × E)
  have he : ∀ᶠ q in 𝓝 p, f.L q = ((-f.b) • gradient A a.metric f.phase.u) q :=
    (f.isOpen.eventually_mem hp).mono fun _ hq => f.phase.generator hq
  have hg := smooth_gradient a.smooth f.isOpen f.phase.smooth
  have hd := a.smooth.cov_congr (X := X) rfl he
  rw [a.smooth.cov_leibniz (f := -f.b) X
      ((hg.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
      ((f.phase.smooth_b.neg.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)),
    act, mvfderiv_neg, neg_apply, Pi.neg_apply] at hd
  change a.metric p (a.smooth.cov X f.L p) y = _
  rw [hd, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, a.smooth.gradient_pairing,
    map_smul, smul_apply, smul_eq_mul, neg_mul (f.b p), ← sub_eq_add_neg]
  rfl

theorem T_derivative_L_pair (hp : p ∈ O) (x : (f.screen.fibre p).plane) :
    a.metric p (a.smooth.cov a.T f.L p) x.val = oneFormEquiv _ (f.zeta p) x.val := by
  have hh : a.metric p (a.smooth.vectorDerivative (gradient A a.metric f.phase.u) p (a.T p))
      x.val = a.metric p (a.smooth.vectorDerivative (gradient A a.metric f.phase.u) p x.val)
        (a.T p) := by
    obtain ⟨W,ho,hw,X,hp',hX,he⟩ := f.screen.local_extension hp x
    rw [← f.phase.hessian_pair hp, ← f.phase.hessian_pair hp, ← he,
      Tensor.hessian_symm _ a.smooth ho hp' (f.phase.smooth.mono hw)
        a.T_smooth.contMDiffOn hX.1]
  have hk : a.metric p (a.smooth.vectorDerivative f.L p x.val) (a.T p) =
      oneFormEquiv _ (f.kappa p) x.val :=
    (f.phase.generator_D_pair hp x).trans (f.kappa_apply x).symm
  have ht : mvfderiv A f.phase.u p (a.T p) = (f.b p)⁻¹ := (f.phase.length hp).2
  rw [f.pair_derivative_L hp, ht] at hk
  rw [SmoothMetric.cov, f.pair_derivative_L hp, f.phase.screen_du hp x,
    hh, f.zeta_apply, f.log_b_derivative hp, ← hk]
  ring

theorem T_derivative_L (hp : p ∈ O) :
    a.smooth.cov a.T f.L p = f.q p • f.L p + f.screen.sharp f.zeta p := by
  let w := a.smooth.cov a.T f.L p
  have ht : a.metric p w (a.T p) = -f.q p := by
    have H := Phase.pair_constant (a := a) f.phase.smooth_L a.T_smooth.contMDiffOn
      (fun q _ => f.phase.generator_T q) f.isOpen hp (a.T p)
    change a.metric p w (a.T p) + a.metric p (a.T p + f.V p)
      (a.smooth.vectorDerivative a.T p (a.T p)) = 0 at H
    rw [map_add, add_apply, Phase.derivative_T_perp, zero_add] at H
    exact (eq_neg_of_add_eq_zero_left H).trans (congrArg Neg.neg (f.phase.log_lapse_N hp))
  have hv : a.metric p w (f.V p) = f.q p := by
    have H : a.metric p w (a.T p + f.V p) = 0 := f.phase.generator_D_null hp (a.T p)
    rw [map_add, ht] at H
    linarith only [H]
  have hproj := f.screen.proj_eq_sharp hp w f.zeta (f.T_derivative_L_pair hp)
  rw [← hproj, f.project_eq hp, ht, hv, show f.L p = a.T p + f.V p from rfl, smul_add, neg_smul]
  change w = _
  abel

theorem T_derivative_V (hp : p ∈ O) :
    a.smooth.cov a.T f.V p = f.q p • a.T p + f.screen.sharp (f.zeta - f.v) p := by
  have h : a.smooth.cov a.T f.L p = a.smooth.cov a.T a.T p + a.smooth.cov a.T f.V p :=
    f.derivative_L hp _
  rw [f.T_derivative_L hp, f.T_derivative hp,
    show f.L p = a.T p + f.V p from rfl, smul_add] at h
  rw [eq_sub_of_add_eq' h.symm, f.screen.sharp_sub]
  abel

theorem V_derivative_L (hp : p ∈ O) :
    a.smooth.cov f.V f.L p = (-f.delta p) • f.L p - f.screen.sharp f.zeta p := by
  have h : a.smooth.cov a.T f.L p + a.smooth.cov f.V f.L p = (-f.d p) • f.L p := by
    rw [SmoothMetric.cov, SmoothMetric.cov, ← map_add]
    exact f.phase.generator_self hp
  rw [eq_sub_of_add_eq' h, f.T_derivative_L hp, f.d_eq, neg_smul, sub_smul, neg_smul]
  abel

theorem V_derivative_V (hp : p ∈ O) :
    a.smooth.cov f.V f.V p = (-f.delta p) • a.T p + f.screen.sharp (f.kappa - f.zeta) p := by
  have h : a.smooth.cov f.V a.T p + a.smooth.cov f.V f.V p = a.smooth.cov f.V f.L p :=
    (f.derivative_L hp _).symm
  rw [eq_sub_of_add_eq' h, f.V_derivative_L hp, f.V_derivative_T hp, f.screen.sharp_sub,
    show f.L p = a.T p + f.V p from rfl, smul_add]
  abel

/-- The intrinsic spatial derivative is identified on the actual Riemannian slice. -/
theorem leaf_derivative_V (hp : p ∈ O) :
    let v := f.phase.leafN p.1
    let h := (a.riemannian p.1 p.1.property).toSmoothMetric
    ((0:ℝ), h.cov v v p.2) = f.screen.sharp (f.kappa - f.zeta) p := by
  intro v h
  let w := f.screen.sharp (f.kappa - f.zeta) p
  have hw := f.screen.sharp_mem hp (f.kappa - f.zeta)
  refine Prod.ext ((Phase.horizontal_iff a p w).mp hw.1).symm ?_
  apply h.nondegenerate p.2
  ext y
  have H := f.phase.derivative_leaf hp (v p.2) y
  have he : ((0:ℝ),v p.2) = f.V p := (f.phase.leafN_eq hp).symm
  rw [he] at H
  change a.metric p (a.smooth.cov f.V f.V p) (0,y) = a.h p.1 p.2 (h.cov v v p.2) y at H
  have ho := a.orthogonal p.1 p.2 y
  rw [leaf_deriv] at ho
  rw [f.V_derivative_V hp, map_add, add_apply, map_smul, smul_apply, ho,
    smul_zero, zero_add, a.metric_apply] at H
  simpa only [mul_zero, zero_add] using H.symm

end Curvature.Optical.Negative
