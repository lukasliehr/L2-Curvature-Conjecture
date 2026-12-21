import Curvature.Einstein.CanonicalSlab
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The initial velocity as a smooth coefficient applied to the rows

Step 3 of `st:fe001-1:waves`. Use the spatial block of the inverse
spacetime metric. On a canonical initial slice this is the inverse
of the spatial metric. On the full reduced domain all the resulting
coefficients are smooth.
-/

open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.EndWaves.Slab

open Reduction (E State decode)
open CanonicalData (symmetrize)

def read (i j : Fin 3) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun z := (decode z).val i.succ j.succ
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }

def slot (a : Fin 4) (i j : Fin 3) : State →L[ℝ] ℝ := (read i j).comp (Reduction.row a)

def inv (z : E) (i j : Fin 3) : ℝ := (decode z).val⁻¹ i.succ j.succ

def tr (z : E) : State →L[ℝ] ℝ :=
  ∑ i, ∑ j, inv z i j • slot 0 i j

def shift (z : E) (i : Fin 3) : State →L[ℝ] ℝ :=
  ∑ j, ∑ l, inv z j l • (slot j.succ l i - (1/2:ℝ) • slot i.succ j l)

theorem tr_apply (z : E) (V : State) :
    tr z V = ∑ i, ∑ j, inv z i j * slot 0 i j V := by
  simp [tr]

theorem shift_apply (z : E) (i : Fin 3) (V : State) :
    shift z i V = ∑ j, ∑ l, inv z j l * (slot j.succ l i V - (1/2:ℝ) * slot i.succ j l V) := by
  simp [shift]

def secondRow (V : State) : Mat 3 := spatial (decode (Reduction.row 0 V)).val

def velocity (z : E) (V : State) : Sym 4 :=
  symmetrize (block (2*tr z V) (fun i => shift z i V) (fun i => shift z i V)
    ((-2:ℝ) • secondRow V))

theorem velocity_val (z : E) (V : State) :
    (velocity z V).val = block (2*tr z V) (fun i => shift z i V) (fun i => shift z i V)
      ((-2:ℝ) • secondRow V) := by
  have he : (secondRow V).IsSymm := (symm (decode (Reduction.row 0 V))).submatrix _
  apply CanonicalData.symmetrize_eq
  rw [Matrix.IsSymm,block_transpose,(he.smul _).eq]

def gauge : E → State →L[ℝ] E := fun z =>
  LinearMap.toContinuousLinearMap {
    toFun V := entryEquiv 4 (velocity z V)
    map_add' := by
      intro U V
      rw [← map_add]
      apply congrArg (entryEquiv 4)
      apply Subtype.ext
      rw [Submodule.coe_add,velocity_val,velocity_val,velocity_val,map_add]
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [secondRow,spatial] <;> ring
    map_smul' := by
      intro c U
      rw [RingHom.id_apply,← map_smul]
      apply congrArg (entryEquiv 4)
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower,velocity_val,velocity_val,map_smul]
      ext i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [secondRow,spatial] <;> ring }

theorem inv_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (fun z => inv z i j) Reduction.domain :=
  inverse_entry decode.contDiff.contDiffOn (fun _ hz => hz.1) i.succ j.succ

theorem gauge_smooth : ContDiffOn ℝ ∞ gauge Reduction.domain := by
  apply contDiffOn_clm_apply.mpr
  intro V
  have ht : ContDiffOn ℝ ∞ (fun z => tr z V) Reduction.domain := by
    simp_rw [tr_apply]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (inv_smooth i j).mul contDiffOn_const
  have hs (i) : ContDiffOn ℝ ∞ (fun z => shift z i V) Reduction.domain := by
    simp_rw [shift_apply]
    exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
      (inv_smooth j l).mul contDiffOn_const
  change ContDiffOn ℝ ∞ ((entryEquiv 4) ∘ fun z => velocity z V) _
  apply (entryEquiv 4).contDiff.comp_contDiffOn
  apply symmetric_smooth
  intro i j
  simp_rw [velocity_val]
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact contDiffOn_const.mul ht
  · exact hs _
  · exact hs _
  · exact contDiffOn_const

end Curvature.Einstein.EndWaves.Slab
