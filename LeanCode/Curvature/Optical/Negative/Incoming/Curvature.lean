import Curvature.Optical.Contraction.Interior
import Curvature.Optical.Contraction.Orientation

/-!
# Curvature in the incoming commutator

For `st:fd109-2:incoming-full`, the curvature acts on L and the
output is paired with the second screen vector. The mixed tensor
is independent of orientation. Resolving it in either orientation
uses the matching signs of the dual curvature and screen area form.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical

theorem Contraction.area_skew {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (s : Screen V) (o : Orientation ℝ V Slot) (x y : s.plane) :
    area s o x y = -area s o y x := by
  rw [area_apply, area_apply]
  have h : ![s.T,s.N,x.val,y.val] = ![s.T,s.N,y.val,x.val] ∘ Equiv.swap (2 : Slot) 3 := by
    funext i
    fin_cases i <;> rfl
  rw [h, AlternatingMap.map_swap _ _ (by decide : (2 : Slot) ≠ 3)]

namespace Negative
open NormalFoliation Contraction

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def incomingCurvature : Tensor.Field (ℝ × E) (I × M) 0 2 :=
  f.screen.projectForm fun p =>
    letI := tangent_finite A p
    Tensor.ofBilinear (-(a.smooth.flat p).toLinearMap.comp
      (a.smooth.ricciEndomorphism p (f.B p) (f.L p)).toLinearMap)

theorem incomingCurvature_apply (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.incomingCurvature p) x y = a.smooth.four p (f.B p) x.val y.val (f.L p) := by
  letI := tangent_finite A p
  rw [bilinear_apply, incomingCurvature, f.screen.projectForm_value, value_bilinear]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Screen.proj_eq _ x.property, Screen.proj_eq _ y.property, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, a.smooth.flat_apply]
  rw [a.smooth.four_swap_first]
  exact congrArg Neg.neg (a.smooth.ricciEndomorphism_pair _ _ _ _)

theorem isForm_incomingCurvature (b : Basis ι ℝ (ℝ × E)) :
    f.screen.IsForm b f.incomingCurvature := by
  apply f.screen.isForm_project
  apply regular_of_values b f.isOpen
  intro W ho hw X hX
  let Y : Fin 4 → TangentField (ℝ × E) (I × M) := ![f.B,X 0,X 1,f.L]
  have hY (i) : SmoothOn (Y i) W := by
    fin_cases i
    · exact f.phase.smooth_Lbar.mono hw
    · exact hX 0
    · exact hX 1
    · exact f.phase.smooth_L.mono hw
  refine (smooth_value ho (regular_mono (a.smooth.smooth_curvatureTensor b)
    (subset_univ W)) hY).congr ?_
  intro p _
  letI := tangent_finite A p
  rw [value_bilinear, LinearMap.neg_apply, LinearMap.neg_apply, value, a.smooth.curvatureTensor_apply,
    a.smooth.four_swap_first]
  exact congrArg Neg.neg (a.smooth.ricciEndomorphism_pair (p := p) (X 0 p) (f.B p) (X 1 p) (f.L p))

theorem incomingCurvature_oriented (hp : p ∈ O) (o : Orientation ℝ (TangentSpace A p) Slot)
    (x y : (f.screen.fibre p).plane) :
    letI := tangent_finite A p
    bilinear (f.incomingCurvature p) x y =
      f.rho p * (f.screen.fibre p).gamma x y - f.sigma p o * area (f.screen.fibre p) o x y := by
  letI := tangent_finite A p
  obtain ⟨e,he,hv⟩ := f.oriented_basis hp o
  have hc := (f.curvature_contraction hp he hv y x).1
  have hs : (f.screen.fibre p).gamma y x = (f.screen.fibre p).gamma x y :=
    (f.screen.validAt hp).symm _ _
  rw [← a.smooth.lower_mixed, curvatureMap, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, hs, area_skew _ _ y x] at hc
  rw [f.incomingCurvature_apply x y, a.smooth.pair_symmetry, a.smooth.four_swap_last, hc]
  ring

end Negative
end Curvature.Optical
