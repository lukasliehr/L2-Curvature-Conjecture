import Curvature.Extension.Classical.Representatives

/-!
# Entries of weak derivatives in the linear constraints

Definition 42.2, `st:classical-extension:coupled`. Each weak derivative
is projected by a bounded linear map of values. This includes extracting
a single entry of a symmetric matrix or a row.
-/

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Curvature.Extension.Classical

open Weighted Mixed

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def entry (i j : Spatial) : Sym →L[ℝ] ℝ :=
  (EuclideanSpace.proj (i, j)).comp Sym.subtypeL

@[simp] theorem entry_apply (i j : Spatial) (v : Sym) : entry i j v = entries v.val i j := rfl

theorem single_index (i : Spatial) : Weighted.multiplicity ![i] = unitIndex i := by
  funext k
  by_cases h : k = i
  · subst k
    simp [Weighted.multiplicity, List.ofFn_succ, unitIndex]
  · simp [Weighted.multiplicity, List.ofFn_succ, unitIndex, h, Ne.symm h]

theorem double_index (i j : Spatial) :
    Weighted.multiplicity ![i,j] = unitIndex i + unitIndex j := by
  have he := prepend_index i (s := 1) ⟨1, ![j]⟩
  rw [add_comm, ← single_index j]
  exact he

def weakEntryT (φ : E →L[ℝ] F) (i : Spatial) : T E →L[ℝ] Z F :=
  (mapField (orderedLayout 0) (-5/2) φ).comp (dT E i)

def weakEntryA (φ : E →L[ℝ] F) (i j : Spatial) : A E →L[ℝ] Z F :=
  (weakEntryT φ i).comp (dA E j)

theorem weakEntryT_repr (φ : E →L[ℝ] F) (i : Spatial) (u : T E) :
    (weakEntryT φ i u).repr =ᵐ[vol ⊤]
      derivative ⊤ (Weighted.multiplicity ![i]) (fun x => φ (u.repr x)) := by
  rw [single_index]
  let α : JetIndex 1 := ⟨unitIndex i, mem_indices.mpr (by simp)⟩
  refine (mapField_repr φ (dT E i u)).trans ?_
  exact ((dT_repr i u).fun_comp φ).trans (derivative_unique (map_weak φ u.mem.1 α)).symm

theorem dTdA_repr (i j : Spatial) (u : A E) :
    (dT E i (dA E j u)).repr =ᵐ[vol ⊤]
      derivative ⊤ (Weighted.multiplicity ![i,j]) u.repr := by
  rw [double_index]
  let α : JetIndex 1 := ⟨unitIndex i, mem_indices.mpr (by simp)⟩
  refine (dT_repr i (dA E j u)).trans ?_
  refine ((dA E j u).mem.1.derivative_congr (dA_repr j u) α).trans ?_
  exact derivative_unique (u.mem.1.first_partial j (mem_indices.mp α.property))

theorem weakEntryA_repr (φ : E →L[ℝ] F) (i j : Spatial) (u : A E) :
    (weakEntryA φ i j u).repr =ᵐ[vol ⊤]
      derivative ⊤ (Weighted.multiplicity ![i,j]) (fun x => φ (u.repr x)) := by
  let α : JetIndex 2 := ⟨Weighted.multiplicity ![i,j], mem_indices.mpr (by
    rw [degree_multiplicity])⟩
  refine (mapField_repr φ (dT E i (dA E j u))).trans ?_
  exact ((dTdA_repr i j u).fun_comp φ).trans (derivative_unique (map_weak φ u.mem.1 α)).symm

end Curvature.Extension.Classical
