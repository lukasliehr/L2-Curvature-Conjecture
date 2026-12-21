import Curvature.Einstein.Reduction.Polarization

/-!
# Explicit rows of the restricted operators

The spatial part of each normalized row remains the derivative of
the corresponding velocity component, with the sign determined by
the wave reduction. This is the identity used to propagate the
spatial-gradient constraint in the linear step.

See `st:fd029-1:reduction-coefficients`.
-/

open Filter Matrix Module Set
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Reduction

def spatialAct (z : E) (U : State) (i : Fin 3) : E :=
  ∑ j, spatial (decode z).val⁻¹ i j • row j.succ U

private theorem repr_spatial (z : E) (U : State) (i : Fin 3) :
    basis.repr (spatialAct z U i) =
      Frozen.matAct (spatial (decode z).val⁻¹) (fun j => entries j.succ U) i := by
  simp only [spatialAct,Frozen.matAct,map_sum,map_smul,repr_row]

private theorem inject_cons (v : E) (w : Fin 3 → E) :
    inject (pack (Fin.cons v w)) = Frozen.pack 0 (basis.repr v) (fun j => basis.repr (w j)) := by
  rw [inject_apply]
  simp only [← repr_row,row_pack,Fin.cons_zero,Fin.cons_succ]

theorem time_apply (z : E) (U : State) :
    A₀ z U = pack (Fin.cons (-((decode z).val⁻¹ 0 0) • row 0 U) (spatialAct z U)) := by
  rw [A₀,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    inject_apply,Frozen.A₀_pack,← inject_adjoint (pack _),inject_cons]
  simp only [map_smul,repr_row,repr_spatial]

theorem space_apply (z : E) (j : Fin 3) (U : State) :
    A z j U = pack (Fin.cons
      ((-2 * Einstein.row (decode z).val⁻¹ j) • row 0 U - spatialAct z U j)
      (fun l => -(spatial (decode z).val⁻¹ j l) • row 0 U)) := by
  rw [A,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    inject_apply,Frozen.A_pack,← inject_adjoint (pack _),inject_cons]
  simp only [map_smul,map_sub,repr_row,repr_spatial]

theorem A₀_time (z : E) (U : State) :
    row 0 (A₀ z U) = -((decode z).val⁻¹ 0 0) • row 0 U := by simp [time_apply]

theorem A₀_space (z : E) (U : State) (i : Fin 3) :
    row i.succ (A₀ z U) = spatialAct z U i := by simp [time_apply]

theorem A_time (z : E) (j : Fin 3) (U : State) :
    row 0 (A z j U) =
      (-2 * Einstein.row (decode z).val⁻¹ j) • row 0 U - spatialAct z U j := by simp [space_apply]

theorem A_space (z : E) (j : Fin 3) (U : State) (i : Fin 3) :
    row i.succ (A z j U) = -(spatial (decode z).val⁻¹ j i) • row 0 U := by simp [space_apply]

theorem spatial_zero {z : E} (hz : z ∈ domain) {U : State}
    (hU : ∀ i, spatialAct z U i = 0) (i : Fin 3) : row i.succ U = 0 := by
  let V := pack (Fin.cons (0:E) (fun k : Fin 3 => row k.succ U))
  have he (j : Fin 3) : spatialAct z V j = spatialAct z U j := by
    simp [V,spatialAct]
  have hv : V = 0 := by
    apply (invertible hz).injective
    rw [map_zero,time_apply,funext he,funext hU]
    apply state_ext
    intro k
    cases k using Fin.cases <;> simp [V]
  have hh := congrArg (row i.succ) hv
  simpa [V] using hh

theorem B_space {z : E} (hz : z ∈ domain) (U : State) (i : Fin 3) :
    row i.succ (B z U U) = 0 := by
  apply spatial_zero hz
  intro j
  rw [← A₀_space,A₀_B hz,row_timeRow]
  simp

theorem P_space {z : E} (hz : z ∈ domain) (j : Fin 3) (U : State) (i : Fin 3) :
    row i.succ (P z j U) = if i = j then -row 0 U else 0 := by
  let V := pack (Pi.single j.succ (-row 0 U))
  have he (l : Fin 3) : spatialAct z V l = -(spatial (decode z).val⁻¹ j l) • row 0 U := by
    have hs : spatial (decode z).val⁻¹ l j = spatial (decode z).val⁻¹ j l :=
      (symm (decode z)).inv.apply _ _
    simp [spatialAct,V,Pi.single_apply,Fin.succ_inj,smul_ite,hs]
  have hu (l : Fin 3) : spatialAct z (P z j U - V) l = 0 := by
    rw [← A₀_space,map_sub,A₀_P hz,map_sub,A_space,A₀_space,he,sub_self]
  have H := spatial_zero hz hu i
  rw [map_sub,sub_eq_zero] at H
  simpa [V,Pi.single_apply] using H

end Curvature.Einstein.Reduction
