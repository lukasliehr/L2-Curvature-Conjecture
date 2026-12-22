import Curvature.Bel.Cuts.FaceDensity.Gram
import Curvature.Bel.Conventions.Fibre

/-!
# Time-first coordinate determinants

For `st:fm010-3:volume-form`, concatenate the real time axis with an
arbitrary spatial basis. This applies to the model and to each tangent
fibre, without a choice of Euclidean structure on the spatial model.
-/

open Module
noncomputable section

namespace Curvature.NormalFoliation.OrientedVolume

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The basis consisting of the time vector and the three spatial vectors. -/
def timeFirst (b : Basis (Fin 3) ℝ V) : Basis (Fin 4) ℝ (ℝ × V) :=
  ((Basis.singleton (Fin 1) ℝ).prod b).reindex finSumFinEquiv

private theorem index_zero : (finSumFinEquiv (m := 1) (n := 3)).symm 0 = Sum.inl 0 :=
  finSumFinEquiv_symm_apply_castAdd 0

private theorem index_succ (i : Fin 3) :
    (finSumFinEquiv (m := 1) (n := 3)).symm i.succ = Sum.inr i := by
  fin_cases i <;> rfl

variable (b c : Basis (Fin 3) ℝ V)

@[simp] theorem timeFirst_zero : timeFirst b 0 = (1,0) := by
  simp [timeFirst,Basis.reindex_apply,index_zero,Basis.prod_apply]

@[simp] theorem timeFirst_succ (i : Fin 3) : timeFirst b i.succ = (0,b i) := by
  simp [timeFirst,Basis.reindex_apply,index_succ,Basis.prod_apply]

@[simp] theorem repr_zero (v : ℝ × V) : (timeFirst b).repr v 0 = v.1 := by
  rw [timeFirst,Basis.repr_reindex_apply,index_zero,Basis.prod_repr_inl,Basis.singleton_repr]

@[simp] theorem repr_succ (v : ℝ × V) (i : Fin 3) :
    (timeFirst b).repr v i.succ = b.repr v.2 i := by
  rw [timeFirst,Basis.repr_reindex_apply,index_succ,Basis.prod_repr_inr]

/-- Expansion along the time row, allowing an arbitrary time scale. -/
theorem det_cons (a : ℝ) (u : Fin 3 → V) :
    (timeFirst b).det (Fin.cons (a,0) (fun i => (0,u i))) = a * b.det u := by
  let C := (timeFirst b).toMatrix (Fin.cons (a,0) (fun i => (0,u i)))
  have hz (i : Fin 3) : C 0 i.succ = 0 := by simp [C,Basis.toMatrix_apply]
  have ht : C 0 0 = a := by simp [C,Basis.toMatrix_apply]
  have hx : C.submatrix Fin.succ Fin.succ = b.toMatrix u := by
    ext i j
    simp [C,Basis.toMatrix_apply]
  rw [Basis.det_apply,Bel.Cuts.FaceDensity.det_first C hz,ht,hx,Basis.det_apply]

theorem det_timeFirst : (timeFirst b).det (timeFirst c) = b.det c := by
  have he : ⇑(timeFirst c) = Fin.cons (1,0) (fun i => (0,c i)) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [he,det_cons,one_mul]

theorem timeFirst_orientation (h : b.orientation = c.orientation) :
    (timeFirst b).orientation = (timeFirst c).orientation := by
  rw [Basis.orientation_eq_iff_det_pos,det_timeFirst,← Basis.orientation_eq_iff_det_pos]
  exact h

end Curvature.NormalFoliation.OrientedVolume
