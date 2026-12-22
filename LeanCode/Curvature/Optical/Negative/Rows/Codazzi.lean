import Curvature.Optical.Negative.Incoming
import Curvature.Optical.Negative.Torsion

/-!
# Codazzi in the outgoing screen slots

For `st:first-optical:fixed-ordinary:rows` evaluate the mixed
curvature on local screen vectors. The symmetric normal terms drop
out of the bracket. The non-screen part of the second test derivative
contributes the product of κ with χ.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

namespace ScreenField

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {U : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M}

theorem screenDerivative_two (b : Basis ι ℝ E) (H : Tensor.Field E M 0 2)
    (X : TangentField E M) (hx : X p ∈ (s.fibre p).plane) (y z : TangentSpace 𝓘(ℝ,E) p) :
    letI := tangent_finite 𝓘(ℝ,E) p
    value (s.screenDerivative b H p) ![X p,y,z] = bilinear (s.derivative b X H p) y z := by
  letI := tangent_finite 𝓘(ℝ,E) p
  rw [bilinear_apply, ← s.screenDerivative_apply b H X hx, value_insert]
  exact congrArg (value _) (by funext i; fin_cases i <;> rfl)

/-- The derivative direction is contracted with the first old covariant slot. -/
def divergence (b : Basis ι ℝ E) (H : Tensor.Field E M 0 2)
    (e : Basis (Fin 2) ℝ (s.fibre p).plane) (x : (s.fibre p).plane) : ℝ :=
  ∑ i, value (s.screenDerivative b H p) ![(e i).val,(e i).val,x.val]

end ScreenField

namespace Negative
open NormalFoliation
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M} (b : Basis ι ℝ (ℝ × E))
    {W : Set (I × M)} {ho : IsOpen W} {hw : W ⊆ O}
    {X Y Z : TangentField (ℝ × E) (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem screen_bracket (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    mlieBracket A X Y p =
      f.screen.vectorDerivative X Y p - f.screen.vectorDerivative Y X p := by
  letI := tangent_finite A p
  let x : (f.screen.fibre p).plane := ⟨_,hX.2 p hp⟩
  let y : (f.screen.fibre p).plane := ⟨_,hY.2 p hp⟩
  rw [← (a.smooth.isLeviCivitaOn ho).torsion hX.1 hY.1 p hp,
    f.screen_derivative_screen hp hY X x.property, f.screen_derivative_screen hp hX Y y.property,
    f.phase.chi_symm (hw hp) y x, f.chiBar_symm (hw hp) y x, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub]

private theorem codazzi_first (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) (hZ : (f.screen.restrict ho hw).IsVector Z) :
    letI := tangent_finite A p
    a.metric p (a.smooth.cov X (a.smooth.cov Y f.L) p) (Z p) =
      bilinear (f.screen.derivative b X f.chi p) (Y p) (Z p) +
      bilinear (f.chi p) (f.screen.vectorDerivative X Y p) (Z p) -
        oneFormEquiv _ (f.kappa p) (Y p) * bilinear (f.chi p) (X p) (Z p) := by
  letI := tangent_finite A p
  have he : (fun q => value (f.chi q) ![Y q,Z q]) =ᶠ[𝓝 p]
      fun q => a.metric q (a.smooth.cov Y f.L q) (Z q) := by
    filter_upwards [ho.eventually_mem hp] with q hq
    letI := tangent_finite A q
    rw [value_two]
    exact f.phase.chi_pair q Y (hY.2 q hq) (hZ.2 q hq)
  have hc : act X (fun q => value (f.chi q) ![Y q,Z q]) p =
      act X (fun q => a.metric q (a.smooth.cov Y f.L q) (Z q)) p :=
    DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (X p)
  have hm : f.screen.vectorDerivative X Z p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  have hL : a.metric p (a.smooth.cov Y f.L p) (f.L p) = 0 := f.phase.generator_D_null (hw hp) _
  have hB : a.metric p (a.smooth.cov Y f.L p) (f.B p) =
      2 * oneFormEquiv _ (f.kappa p) (Y p) := f.derivative_L_B_pair (hw hp) _ (hY.2 p hp)
  rw [f.screen.derivative_two hp (f.phase.isForm_chi b) hY hZ, hc,
    (a.smooth.isLeviCivitaOn ho).compatible hX.1 (a.smooth.cov_smooth ho hY.1
      (f.phase.smooth_L.mono hw)) hZ.1 p hp, f.screen_derivative_screen hp hZ X (hX.2 p hp),
    map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hL, hB,
    f.phase.chi_pair p Y (hY.2 p hp) hm]
  ring

theorem codazzi_screen (hp : p ∈ W) (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) (hZ : (f.screen.restrict ho hw).IsVector Z) :
    letI := tangent_finite A p
    a.smooth.four p (X p) (Y p) (Z p) (f.L p) =
      bilinear (f.screen.derivative b X f.chi p) (Y p) (Z p) -
      bilinear (f.screen.derivative b Y f.chi p) (X p) (Z p) -
        oneFormEquiv _ (f.kappa p) (Y p) * bilinear (f.chi p) (X p) (Z p) +
        oneFormEquiv _ (f.kappa p) (X p) * bilinear (f.chi p) (Y p) (Z p) := by
  letI := tangent_finite A p
  have hx : f.screen.vectorDerivative X Y p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  have hy : f.screen.vectorDerivative Y X p ∈ (f.screen.fibre p).plane :=
    (f.screen.validAt (hw hp)).proj_mem _
  rw [a.smooth.lower_mixed, a.smooth.mixed_eq_commutator ho hX.1 hY.1 (f.phase.smooth_L.mono hw) hp,
    map_sub, sub_apply, map_sub, sub_apply, f.codazzi_first b hp hX hY hZ,
    f.codazzi_first b hp hY hX hZ, SmoothMetric.cov, f.screen_bracket hp hX hY,
    map_sub, map_sub, sub_apply, f.phase.chi_pair p _ hx (hZ.2 p hp),
    f.phase.chi_pair p _ hy (hZ.2 p hp)]
  unfold SmoothMetric.cov
  ring

end Negative
end Curvature.Optical
