import Curvature.Geometry.OpticalNormalization
import Curvature.Geometry.GeometricCurvature

/-!
# Projection along the null direction

For a vector orthogonal to the generator, projecting to the screen
only changes its generator component. Both occurrences of such a
projection in the derivative of the null second form can be removed.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation VectorField

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable {W : Set (I × M)} {X Y : TangentField (ℝ × E) (I × M)}

theorem screen_L {x : TangentSpace A p} (hx : x ∈ (f.screen.fibre p).plane) :
    a.metric p (f.L p) x = 0 := by
  have ht : a.metric p (a.T p) x = 0 := hx.1
  have hn : a.metric p (f.N p) x = 0 := hx.2
  change a.metric p (a.T p + f.N p) x = _
  rw [map_add,add_apply,ht,hn,add_zero]

theorem proj_perp (hp : p ∈ U) (v : TangentSpace A p) (hv : a.metric p v (f.L p) = 0) :
    (f.screen.fibre p).proj v = v + a.metric p v (a.T p) • f.L p := by
  change a.metric p v (a.T p + f.N p) = 0 at hv
  rw [map_add] at hv
  rw [(f.screen.validAt hp).proj_formula]
  change v + a.metric p v (a.T p) • a.T p - a.metric p v (f.N p) • f.N p =
    v + a.metric p v (a.T p) • (a.T p + f.N p)
  rw [eq_neg_of_add_eq_zero_right hv,neg_smul,sub_neg_eq_add,smul_add,add_assoc]

theorem cov_screen_perp (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : (f.screen.restrict ho hw).IsVector X) :
    a.metric p (a.smooth.cov f.L X p) (f.L p) = 0 := by
  have he := pair_constant (a := a) hX.1 (f.smooth_L.mono hw)
    (fun q hq => (a.metric_symm q _ _).trans (f.screen_L (hX.2 q hq))) ho hp (f.L p)
  change a.metric p (a.smooth.cov f.L X p) (f.L p) +
    a.metric p (X p) (a.smooth.cov f.L f.L p) = 0 at he
  rw [f.generator_self (hw hp),map_smul,a.metric_symm p (X p),f.screen_L (hX.2 p hp),
    smul_zero,add_zero] at he
  exact he

theorem cov_proj_pair (hp : p ∈ U) {y : TangentSpace A p}
    (hy : y ∈ (f.screen.fibre p).plane) (v : TangentSpace A p)
    (hv : a.metric p v (f.L p) = 0) :
    a.metric p (a.smooth.vectorDerivative f.L p ((f.screen.fibre p).proj v)) y =
      a.metric p (a.smooth.vectorDerivative f.L p v) y := by
  have h := f.generator_self hp
  rw [SmoothMetric.cov] at h
  rw [f.proj_perp hp v hv,map_add,map_smul,h,map_add,add_apply,map_smul,smul_apply,
    map_smul,smul_apply,f.screen_L hy,smul_zero,smul_zero,add_zero]

theorem generator_square (hp : p ∈ U) {x y : TangentSpace A p}
    (hx : x ∈ (f.screen.fibre p).plane) (hy : y ∈ (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.chiSquare p) x y =
      a.metric p (a.smooth.vectorDerivative f.L p (a.smooth.vectorDerivative f.L p x)) y := by
  letI := tangent_finite A p
  let h := f.screen.validAt hp
  change bilinear ((f.screen.fibre p).square (f.chi p)) x y = _
  rw [Screen.square_apply,Screen.proj_eq _ hx,Screen.proj_eq _ hy,
    f.chi_apply,Screen.proj_eq _ hy,Screen.proj_eq _ (h.sharpLeft_mem _ _),
    chi,f.screen.second_sharp f.L hp,Screen.proj_eq _ hx,
    f.cov_proj_pair hp hy _ (f.generator_D_null hp x)]

theorem bracket_pair (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : (f.screen.restrict ho hw).IsVector X) {y : TangentSpace A p}
    (hy : y ∈ (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov (mlieBracket A f.L X) f.L p) y =
      bilinear (f.chi p) (f.screen.vectorDerivative f.L X p) y -
        bilinear (f.chiSquare p) (X p) y := by
  letI := tangent_finite A p
  have ht := a.smooth.cov_torsion
    ((f.smooth_L.contMDiffAt (f.isOpen.mem_nhds (hw hp))).mdifferentiableAt (by simp))
    ((hX.1.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
  have hD : f.screen.vectorDerivative f.L X p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  rw [SmoothMetric.cov,← ht,map_sub,map_sub,sub_apply,
    f.generator_square (hw hp) (hX.2 p hp) hy,f.chi_apply,Screen.proj_eq _ hy,
    Screen.proj_eq _ hD]
  exact congrArg (· - a.metric p (a.smooth.vectorDerivative f.L p
    (a.smooth.vectorDerivative f.L p (X p))) y)
    (f.cov_proj_pair (hw hp) hy _ (f.cov_screen_perp ho hw hp hX)).symm

end Curvature.Optical.Phase
