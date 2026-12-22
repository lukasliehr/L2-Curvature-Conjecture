import Curvature.Optical.Negative

/-!
# Resolving the derivatives of the time normal

Lemma 73.3 (`st:mainresultpres:retained-null:frame`). A projection
can be identified by pairing with arbitrary screen vectors. The
complementary components use the timelike and the spatial normal,
including the minus sign in the definition of k.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical
open Tensor (oneFormEquiv)

namespace ScreenField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {U : Set M} {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g}
    (s : ScreenField hg U) {p : M}

theorem proj_eq_sharp (hp : p ∈ U) (v : TangentSpace 𝓘(ℝ,E) p) (F : Tensor.Field E M 0 1)
    (hv : ∀ x : (s.fibre p).plane, g p v x.val = oneFormEquiv _ (F p) x.val) :
    (s.fibre p).proj v = s.sharp F p := by
  letI := tangent_finite 𝓘(ℝ,E) p
  let h := s.validAt hp
  have he : h.project v = ⟨s.sharp F p,s.sharp_mem hp F⟩ := by
    apply h.screenFlat.injective
    ext x
    rw [h.screenFlat_apply, h.screenFlat_apply, Screen.gamma_apply, h.project_coe,
      Screen.proj_pair]
    exact (hv x).trans (s.sharp_pair F x).symm
  exact congrArg Subtype.val he

theorem sharp_add (F G : Tensor.Field E M 0 1) (p : M) :
    s.sharp (F + G) p = s.sharp F p + s.sharp G p := by
  simp only [sharp, project, Pi.add_apply, map_add]

theorem sharp_neg (F : Tensor.Field E M 0 1) (p : M) :
    s.sharp (-F) p = -s.sharp F p := by
  simp only [sharp, project, Pi.neg_apply, map_neg]

theorem sharp_sub (F G : Tensor.Field E M 0 1) (p : M) :
    s.sharp (F - G) p = s.sharp F p - s.sharp G p := by
  simp only [sharp, project, Pi.sub_apply, map_sub]

end ScreenField

namespace Negative
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

theorem derivative_L (hp : p ∈ O) (x : TangentSpace A p) :
    a.smooth.vectorDerivative f.L p x =
      a.smooth.vectorDerivative a.T p x + a.smooth.vectorDerivative f.V p x := by
  let X : TangentField (ℝ × E) (I × M) := fun _ => (x : ℝ × E)
  have he := a.smooth.cov_linear_field X (a.T_smooth.mdifferentiable (by simp) p)
    ((f.phase.smooth_N.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)) 1
  simp only [one_smul] at he
  exact he

theorem derivative_B (hp : p ∈ O) (x : TangentSpace A p) :
    a.smooth.vectorDerivative f.B p x =
      (2 : ℝ) • a.smooth.vectorDerivative a.T p x - a.smooth.vectorDerivative f.L p x := by
  let X : TangentField (ℝ × E) (I × M) := fun _ => (x : ℝ × E)
  have he : a.smooth.vectorDerivative f.B p x =
      a.smooth.vectorDerivative a.T p x - a.smooth.vectorDerivative f.V p x := by
    have H := a.smooth.cov_linear_field X (a.T_smooth.mdifferentiable (by simp) p)
      ((f.phase.smooth_N.contMDiffAt (f.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)) (-1)
    simp only [neg_one_smul, ← sub_eq_add_neg] at H
    exact H
  rw [he, f.derivative_L hp, two_smul]
  abel

theorem T_derivative (hp : p ∈ O) :
    a.smooth.cov a.T a.T p = f.q p • f.V p + f.screen.sharp f.v p := by
  have hv := f.screen.proj_eq_sharp hp (a.smooth.cov a.T a.T p) f.v (by
    intro x
    rw [f.v_apply, Phase.acceleration_T, a.metric_apply]
    simp only [mul_zero, zero_mul, zero_add])
  have ht : a.metric p (a.smooth.cov a.T a.T p) (a.T p) = 0 := by
    rw [a.metric_symm]
    exact Phase.derivative_T_perp a p _
  have hq : a.metric p (a.smooth.cov a.T a.T p) (f.V p) = f.q p :=
    (a.metric_symm p _ _).trans (f.phase.log_lapse_N hp)
  rw [← hv, f.project_eq hp, ht, hq, zero_smul]
  abel

theorem V_derivative_T (hp : p ∈ O) :
    a.smooth.cov f.V a.T p = (-f.delta p) • f.V p - f.screen.sharp f.kappa p := by
  have ht : a.metric p (a.smooth.cov f.V a.T p) (a.T p) = 0 := by
    rw [a.metric_symm]
    exact Phase.derivative_T_perp a p _
  have hv : a.metric p (a.smooth.cov f.V a.T p) (f.V p) = -f.delta p := by
    have he : ((0:ℝ),(f.V p : ℝ × E).2) = f.V p := Prod.ext (f.phase.horizontal_N p).symm rfl
    rw [delta, f.phase.kappa_apply, he, neg_neg]
  rw [kappa, f.screen.sharp_neg, f.screen.sharp_lower hp, ScreenField.project,
    f.project_eq hp, ht, hv, zero_smul]
  abel

theorem L_derivative_T (hp : p ∈ O) :
    a.smooth.cov f.L a.T p = (-f.d p) • f.V p + f.screen.sharp f.zetaBar p := by
  change a.smooth.vectorDerivative a.T p (a.T p + f.V p) = _
  rw [map_add]
  change a.smooth.cov a.T a.T p + a.smooth.cov f.V a.T p = _
  rw [f.T_derivative hp, f.V_derivative_T hp, zetaBar, kappaBar, f.screen.sharp_neg,
    f.screen.sharp_sub, f.d_eq, neg_smul, neg_smul, sub_smul]
  abel

theorem B_derivative_T (hp : p ∈ O) :
    a.smooth.cov f.B a.T p = f.nu p • f.V p + f.screen.sharp (f.v + f.kappa) p := by
  change a.smooth.vectorDerivative a.T p (a.T p - f.V p) = _
  rw [map_sub]
  change a.smooth.cov a.T a.T p - a.smooth.cov f.V a.T p = _
  rw [f.T_derivative hp, f.V_derivative_T hp, f.screen.sharp_add, nu, Pi.add_apply,
    add_smul, neg_smul]
  abel

end Negative
end Curvature.Optical
