import Curvature.Optical.Negative.Incoming.Operations
import Curvature.Optical.Negative.Torsion.Bracket

/-!
# Components of the derivative of the unit time normal

For `st:fd096-1:acceleration-identity`, retain the two projected
derivatives of the test fields. Thus no parallelism assumption on
their extension in the phase domain will be needed.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}
    {W : Set (I × M)} {ho : IsOpen W} {hw : W ⊆ O}
    {X Y : TangentField (ℝ × E) (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem derivative_T_kP (x y : TangentSpace A p) (hx : x ∈ (f.screen.fibre p).plane)
    (hy : y ∈ (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.metric p (a.smooth.vectorDerivative a.T p x) y = -bilinear (f.kP p) x y := by
  letI := tangent_finite A p
  rw [kP,Pi.neg_apply,bilinear_apply,value,map_neg,neg_neg]
  change _ = value (f.screen.second a.T p) ![x,y]
  rw [← bilinear_apply,f.screen.second_apply,Screen.proj_eq _ hx,Screen.proj_eq _ hy]

theorem derivative_T_kappa (hp : p ∈ O) (x : TangentSpace A p)
    (hx : x ∈ (f.screen.fibre p).plane) :
    a.metric p (a.smooth.vectorDerivative a.T p x) (f.L p) = -oneFormEquiv _ (f.kappa p) x := by
  have hh := Phase.pair_constant (a := a) f.phase.smooth_L a.T_smooth.contMDiffOn
    (fun q _ => f.phase.generator_T q) f.isOpen hp x
  rw [a.metric_symm p (f.L p), f.phase.generator_D_pair hp ⟨x,hx⟩] at hh
  rw [f.kappa_apply ⟨x,hx⟩]
  exact eq_neg_of_add_eq_zero_right hh

theorem derivative_T_F (hp : p ∈ O) (y : TangentSpace A p)
    (hy : y ∈ (f.screen.fibre p).plane) :
    a.metric p (a.smooth.cov f.L a.T p) y = -oneFormEquiv _ (f.kappaBar p) y := by
  have hv : a.metric p (f.V p) y = 0 := hy.2
  rw [f.L_derivative_T hp,map_add,add_apply,map_smul,smul_apply,hv,smul_zero,zero_add,
    f.screen.sharp_pair _ ⟨y,hy⟩,zetaBar,Pi.neg_apply,map_neg,LinearMap.neg_apply]

theorem derivative_V_theta (hp : p ∈ O) (x y : TangentSpace A p)
    (hx : x ∈ (f.screen.fibre p).plane) (hy : y ∈ (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.metric p (a.smooth.vectorDerivative f.V p x) y =
      bilinear (f.chi p) x y + bilinear (f.kP p) x y := by
  letI := tangent_finite A p
  rw [f.phase.chi_apply,Screen.proj_eq _ hx,Screen.proj_eq _ hy,f.derivative_L hp,
    map_add,add_apply,f.derivative_T_kP _ _ hx hy]
  ring

theorem acceleration_slot (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov X a.T p) (a.smooth.cov f.L Y p) =
      -bilinear (f.kP p) (X p) (f.screen.vectorDerivative f.L Y p) +
        oneFormEquiv _ (f.kappa p) (X p) * oneFormEquiv _ (f.kappaBar p) (Y p) := by
  letI := tangent_finite A p
  have hm : f.screen.vectorDerivative f.L Y p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  rw [f.L_derivative_screen hp hY,map_add,map_smul,smul_eq_mul,SmoothMetric.cov,
    f.derivative_T_kP _ _ (hX.2 p hp) hm,f.derivative_T_kappa (hw hp) _ (hX.2 p hp),
    zetaBar,Pi.neg_apply,map_neg,LinearMap.neg_apply]
  ring

theorem acceleration_normal (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov f.L a.T p) (a.smooth.cov X Y p) =
      -oneFormEquiv _ (f.kappaBar p) (f.screen.vectorDerivative X Y p) +
        f.d p * (bilinear (f.chi p) (X p) (Y p) + bilinear (f.kP p) (X p) (Y p)) := by
  letI := tangent_finite A p
  have hm : f.screen.vectorDerivative X Y p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  have hn : a.metric p (f.V p) (a.smooth.cov X Y p) =
      -(bilinear (f.chi p) (X p) (Y p) + bilinear (f.kP p) (X p) (Y p)) := by
    have hh := Phase.pair_constant (a := a) (Y := f.V) (Z := Y) (c := 0) (f.phase.smooth_N.mono hw)
      hY.1 (fun _ hq => (hY.2 _ hq).2) ho hp (X p)
    rw [f.derivative_V_theta (hw hp) _ _ (hX.2 p hp) (hY.2 p hp)] at hh
    exact eq_neg_of_add_eq_zero_right hh
  have hz : a.metric p (f.screen.sharp f.zetaBar p) (a.smooth.cov X Y p) =
      oneFormEquiv _ (f.zetaBar p) (f.screen.vectorDerivative X Y p) := by
    let z : (f.screen.fibre p).plane := ⟨_,f.screen.sharp_mem (hw hp) f.zetaBar⟩
    rw [← f.screen.sharp_pair f.zetaBar ⟨_,hm⟩,a.metric_symm p _ (a.smooth.cov X Y p),
      a.metric_symm p _ (f.screen.vectorDerivative X Y p)]
    exact ((f.screen.fibre p).proj_pair _ z).symm
  rw [f.L_derivative_T (hw hp),map_add,add_apply,map_smul,smul_apply,smul_eq_mul,hn,hz,
    zetaBar,Pi.neg_apply,map_neg,LinearMap.neg_apply]
  ring

end Curvature.Optical.Negative
