import Curvature.Einstein.BottomConstraints.Extensions
import Curvature.Geometry.NormalFoliation.Evolution

/-!
# The signed second form in normal coordinates

In `st:fd029-7:bottom-constraints` the mixed Christoffel symbol is
lowered before evaluating it. The spatial derivatives of the mixed
metric entries vanish, as does the pairing of the derivative of the
reciprocal lapse with a spatial vector.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.BottomConstraints

open Sobolev (axis)
open NormalFoliation (form_derivative)

theorem ambient_apply (n : X → ℝ) (g : X → Sym 3) (z u v : X) :
    ambient n g z u v =
      -(n z)^2 * (u 0 * v 0) + RicciCoordinates.form (g z).val (spacePart u) (spacePart v) := by
  change RicciCoordinates.form (block (-(n z)^2) 0 0 (g z).val) u v = _
  rw [RicciCoordinates.form_apply,RicciCoordinates.form_apply]
  simp only [Fin.sum_univ_succ (n := 3),block_zero,block_succ,prepend_zero,prepend_succ,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,zero_add]
  rfl

theorem ambient_spatial (n : X → ℝ) (g : X → Sym 3) (z : X) (v w : SpatialVector) :
    ambient n g z (point 0 v) (point 0 w) = RicciCoordinates.form (g z).val v w := by
  simp [ambient_apply]

theorem time_orthogonal (n : X → ℝ) (g : X → Sym 3) (z : X) (v : SpatialVector) :
    ambient n g z (axis 0) (point 0 v) = 0 := by
  rw [← spacetime_time,spacetime_apply]
  simp [ambient_apply]

theorem normal_orthogonal (n : X → ℝ) (g : X → Sym 3) (z : X) (v : SpatialVector) :
    ambient n g z (normal n z) (point 0 v) = 0 := by
  rw [normal,map_smul,smul_apply,time_orthogonal,smul_zero]

variable {s : ℝ} {U : Set SpatialVector} {n : X → ℝ} {g : X → Sym 3} {z : X}

theorem normal_time (g : X → Sym 3) (hn : 0 < n z) :
    ambient n g z (normal n z) (axis 0) = -n z := by
  have ht : ambient n g z (axis 0) (axis 0) = -(n z)^2 := metric_axis _ _ _ _
  rw [normal,map_smul,smul_apply,ht,smul_eq_mul]
  field_simp

theorem normal_unit (g : X → Sym 3) (hn : 0 < n z) :
    ambient n g z (normal n z) (normal n z) = -1 := by
  rw [show normal n z = (n z)⁻¹ • axis 0 from rfl, map_smul (ambient n g z _)]
  change (n z)⁻¹ • ambient n g z (normal n z) (axis 0) = _
  rw [normal_time g hn,smul_eq_mul]
  field_simp

namespace NormalExtension

variable (A : NormalExtension s U n g)

private theorem mixed (hz : z ∈ A.V) (i j : Fin 3) :
    ambient A.N A.G z (Chart.christoffel (ambient A.N A.G) z (axis i.succ) (axis 0))
      (axis j.succ) = (1/2:ℝ) * (fderiv ℝ A.G z (axis 0)).val i j := by
  have hn := A.openSet.mem_nhds hz
  have ha := (A.metric.smooth.contDiffAt hn).differentiableAt (by simp)
  have hg := (A.spatial.contDiffAt hn).differentiableAt (by simp)
  have ht (w : X) (l : Fin 3) :
      fderiv ℝ (ambient A.N A.G) z w (axis 0) (axis l.succ) = 0 := by
    have he : (fun y => ambient A.N A.G y (axis 0) (axis l.succ)) = fun _ => 0 :=
      funext fun _ => metric_axis _ _ _ _
    rw [← form_derivative ha,he,fderiv_const_apply,zero_apply]
  let L := (entry 3 i j).comp (selfAdjoint.submodule ℝ (Mat 3)).subtypeL
  have he : (fun y => ambient A.N A.G y (axis i.succ) (axis j.succ)) = L ∘ A.G :=
    funext fun _ => metric_axis _ _ _ _
  rw [A.metric.christoffel_lower hz,ht,A.metric.fderiv_symm hz (axis j.succ) (axis i.succ),
    ht,zero_add,sub_zero,← form_derivative ha,he,(L.hasFDerivAt.comp z hg.hasFDerivAt).fderiv]
  rfl

/-- Every positive normal extension gives the same signed second form
on the original side, including at the endpoints. -/
theorem second_eq (d : Data s U n g) (hz : z ∈ domain s U ∩ A.V) (i j : Fin 3) :
    second (domain s U) n g z i j =
      -ambient A.N A.G z (fderiv ℝ (normal A.N) z (axis i.succ) +
        Chart.christoffel (ambient A.N A.G) z (axis i.succ) (normal A.N z)) (axis j.succ) := by
  have hd := ((A.lapse.inv fun y hy => (A.positive y hy).ne').contDiffAt
    (A.openSet.mem_nhds hz.2)).differentiableAt (by simp)
  have hd' : fderiv ℝ (normal A.N) z = (fderiv ℝ A.N⁻¹ z).smulRight (axis 0 : X) :=
    fderiv_smul_const hd _
  have ht : ambient A.N A.G z (axis 0) (axis j.succ) = 0 := metric_axis _ _ _ _
  rw [second,Matrix.smul_apply,smul_eq_mul,A.derivative d hz,← A.lapse_eq hz,normal,
    hd',ContinuousLinearMap.smulRight_apply,map_smul,map_add,add_apply,
    map_smul,smul_apply,ht,smul_zero,zero_add,map_smul,smul_apply,A.mixed hz.2,
    smul_eq_mul,mul_inv_rev]
  ring

end NormalExtension
end Curvature.Einstein.BottomConstraints
