import Curvature.Optical.Negative.Frame.Temporal

/-!
# Connection of the normalized null pair

Lemma 73.3 (`st:mainresultpres:retained-null:frame`). Resolve each
ambient derivative into its screen and null components. The formula
for the incoming form uses both free screen slots of k.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem L_b (hp : p ∈ O) : act f.L f.b p = -f.b p * f.d p := f.phase.generator_b hp

theorem L_derivative_L (hp : p ∈ O) :
    a.smooth.cov f.L f.L p = (-f.d p) • f.L p := f.phase.generator_self hp

theorem L_derivative_B (hp : p ∈ O) :
    a.smooth.cov f.L f.B p = f.d p • f.B p + (2 : ℝ) • f.screen.sharp f.zetaBar p := by
  have he : a.smooth.cov f.L f.B p =
      (2 : ℝ) • a.smooth.cov f.L a.T p - a.smooth.cov f.L f.L p := f.derivative_B hp _
  rw [he, f.L_derivative_T hp, f.L_derivative_L hp, show f.L p = a.T p + f.V p from rfl,
    show f.B p = a.T p - f.V p from rfl]
  module

theorem B_derivative_L (hp : p ∈ O) :
    a.smooth.cov f.B f.L p = f.nu p • f.L p + (2 : ℝ) • f.screen.sharp f.zeta p := by
  have he : a.smooth.cov f.B f.L p = a.smooth.cov a.T f.L p - a.smooth.cov f.V f.L p :=
    map_sub _ _ _
  rw [he, f.T_derivative_L hp, f.V_derivative_L hp, nu, Pi.add_apply]
  module

theorem B_derivative_B (hp : p ∈ O) :
    a.smooth.cov f.B f.B p = (-f.nu p) • f.B p + (2 : ℝ) • f.screen.sharp f.xi p := by
  have he : a.smooth.cov f.B f.B p =
      (2 : ℝ) • a.smooth.cov f.B a.T p - a.smooth.cov f.B f.L p := f.derivative_B hp _
  rw [he, f.B_derivative_T hp, f.B_derivative_L hp, show f.L p = a.T p + f.V p from rfl,
    show f.B p = a.T p - f.V p from rfl, xi, f.screen.sharp_sub, add_comm f.v f.kappa]
  module

theorem chiBar_eq (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chiBar p) x y = -bilinear (f.chi p) x y - 2 * bilinear (f.kP p) x y := by
  letI := tangent_finite A p
  rw [f.chiBar_apply, f.phase.chi_apply, Screen.proj_eq _ x.property, Screen.proj_eq _ y.property,
    f.derivative_B hp, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, f.kP_apply,
    a.second_apply, f.horizontal x, f.horizontal y]
  ring

theorem chiBar_symm (hp : p ∈ O) (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chiBar p) x y = bilinear (f.chiBar p) y x := by
  letI := tangent_finite A p
  rw [f.chiBar_eq hp, f.chiBar_eq hp, f.phase.chi_symm hp x y,
    f.kP_apply, f.kP_apply, Phase.spatial_second_symm]

theorem screen_derivative_L (hp : p ∈ O) (x : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.smooth.vectorDerivative f.L p x.val =
      (f.screen.fibre p).sharpLeft (f.chi p) x.val - oneFormEquiv _ (f.kappa p) x.val • f.L p := by
  letI := tangent_finite A p
  rw [f.kappa_apply]
  exact f.phase.generator_D hp x

theorem screen_derivative_B (hp : p ∈ O) (x : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.smooth.vectorDerivative f.B p x.val =
      (f.screen.fibre p).sharpLeft (f.chiBar p) x.val + oneFormEquiv _ (f.kappa p) x.val • f.B p := by
  letI := tangent_finite A p
  let w := a.smooth.vectorDerivative f.B p x.val
  have ht : a.metric p w (a.T p) = -oneFormEquiv _ (f.kappa p) x.val := by
    have H := Phase.derivative_T_perp a p x.val
    rw [a.metric_symm] at H
    rw [show w = _ from f.derivative_B hp x.val, map_sub, sub_apply, map_smul, smul_apply,
      H, smul_zero, zero_sub, f.kappa_apply, f.phase.generator_D_pair hp]
    rfl
  have hv : a.metric p w (f.V p) = -oneFormEquiv _ (f.kappa p) x.val := by
    have hnull (q : I × M) (hq : q ∈ O) : a.metric q (f.B q) (f.B q) = 0 := by
      change a.metric q (a.T q - f.V q) (a.T q - f.V q) = 0
      rw [map_sub (a.metric q), sub_apply, map_sub, map_sub, a.unit, f.phase.orthogonal, f.phase.unit hq,
        a.metric_symm q (f.V q), f.phase.orthogonal]
      norm_num
    have hh := Phase.pair_constant (a := a) f.phase.smooth_Lbar f.phase.smooth_Lbar
      hnull f.isOpen hp x.val
    change a.metric p w (f.B p) + a.metric p (f.B p) w = 0 at hh
    rw [a.metric_symm p (f.B p), show f.B p = a.T p - f.V p from rfl, map_sub, ht] at hh
    linarith only [hh]
  rw [chiBar, f.screen.second_sharp f.B hp, Screen.proj_eq _ x.property,
    f.project_eq hp, ht, hv, show f.B p = a.T p - f.V p from rfl,
    smul_sub, neg_smul, neg_smul]
  abel

theorem screen_rows (hp : p ∈ O) {e : Basis ι ℝ (f.screen.fibre p).plane}
    (he : Observer.OrthoFrame (f.screen.fibre p).gamma e) (i : ι) :
    letI := tangent_finite A p
    a.smooth.vectorDerivative f.L p (e i).val =
        (∑ j, bilinear (f.chi p) (e i) (e j) • (e j).val) -
          oneFormEquiv _ (f.kappa p) (e i).val • f.L p ∧
    a.smooth.vectorDerivative f.B p (e i).val =
        (∑ j, bilinear (f.chiBar p) (e i) (e j) • (e j).val) +
          oneFormEquiv _ (f.kappa p) (e i).val • f.B p := by
  letI := tangent_finite A p
  rw [f.screen_derivative_L hp (e i), f.screen_derivative_B hp (e i),
    (f.screen.validAt hp).sharpLeft_sum he, (f.screen.validAt hp).sharpLeft_sum he]
  exact ⟨rfl,rfl⟩

end Curvature.Optical.Negative
