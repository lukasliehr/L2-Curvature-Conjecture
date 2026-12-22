import Curvature.Geometry.OpticalBasic.Connection.Temporal
import Curvature.Geometry.OpticalBasic.Null

/-!
# Screen derivatives of the null generator

The null and time pairings determine the two complementary components.
The projected derivative is the metric dual of the screen second form.
This completes part (4) of `st:geometry:optical-basic`.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

theorem generator_D_null (hp : p ∈ U) (x : TangentSpace A p) :
    a.metric p (a.smooth.vectorDerivative f.L p x) (f.L p) = 0 := by
  have hh := pair_constant (a := a) f.smooth_L f.smooth_L
    (fun _ hq => f.generator_null hq) f.isOpen hp x
  rw [a.metric_symm p (f.L p)] at hh
  linarith

theorem generator_D_pair (hp : p ∈ U) (x : (f.screen.fibre p).plane) :
    a.metric p (a.smooth.vectorDerivative f.L p x.val) (a.T p) =
      f.kappa p (x.val : ℝ × E).2 := by
  have hh := pair_constant (a := a) f.smooth_L a.T_smooth.contMDiffOn
    (fun q _ => f.generator_T q) f.isOpen hp x.val
  have hx : ((0:ℝ),(x.val : ℝ × E).2) = x.val :=
    Prod.ext ((horizontal_iff a p x.val).mp x.property.1).symm rfl
  have hn : ((0:ℝ),(f.N p : ℝ × E).2) = f.N p := Prod.ext (f.horizontal_N p).symm rfl
  rw [kappa,spatial_second_symm,a.second_apply,hx,hn]
  rw [show f.L p = a.T p + f.N p from rfl,map_add,add_apply,
    derivative_T_perp,a.metric_symm p (f.N p),zero_add] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem generator_D (hp : p ∈ U) (x : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.smooth.vectorDerivative f.L p x.val =
      (f.screen.fibre p).sharpLeft (f.chi p) x.val -
        f.kappa p (x.val : ℝ × E).2 • f.L p := by
  letI := tangent_finite A p
  let V := a.smooth.vectorDerivative f.L p x.val
  have ht := f.generator_D_pair hp x
  have hn : a.metric p V (f.N p) = -f.kappa p (x.val : ℝ × E).2 := by
    have hh := f.generator_D_null hp x.val
    rw [show f.L p = a.T p + f.N p from rfl,map_add,ht] at hh
    exact eq_neg_of_add_eq_zero_right hh
  rw [chi,f.screen.second_sharp f.L hp,Screen.proj_eq _ x.property,
    (f.screen.validAt hp).proj_formula]
  change V = V + a.metric p V (a.T p) • a.T p - a.metric p V (f.N p) • f.N p -
    f.kappa p (x.val : ℝ × E).2 • (a.T p + f.N p)
  change a.metric p V (a.T p) = _ at ht
  rw [ht,hn,neg_smul,smul_add]
  abel

end Curvature.Optical.Phase
