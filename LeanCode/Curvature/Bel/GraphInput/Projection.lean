import Curvature.Bel.Region
import Curvature.Bel.Cuts.FaceDensity.Gram

/-!
# Spatial Jacobian of a graph

For the three graph faces the derivative of the defining function
on the time axis has absolute value one. Thus the absolute Jacobian
of the full level chart is the spatial Jacobian of its zero section.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff Topology Matrix
noncomputable section

namespace Curvature.Bel.GraphInput

open Sobolev (axis)

abbrev proj := ContinuousLinearMap.snd ℝ ℝ ChartSpace

abbrev spatial := ContinuousLinearMap.inr ℝ ℝ ChartSpace

def timeChange (l : ChartPoint →L[ℝ] ℝ) : ChartPoint →L[ℝ] ChartPoint :=
  l.prod proj

theorem repr_zero (p : ChartPoint) : Region.basis.repr p 0 = p.1 := by
  simp [Region.basis,Bel.basis,Einstein.point]

theorem repr_succ (p : ChartPoint) (i : Spatial) : Region.basis.repr p i.succ = p.2 i := by
  simp [Region.basis,Bel.basis,Einstein.point]

theorem det_spatial (D : ChartPoint →L[ℝ] ChartPoint)
    (h : ∀ u, (D u).1 = u.1) : D.det = (proj.comp (D.comp spatial)).det := by
  let A := LinearMap.toMatrix Region.basis Region.basis D.toLinearMap
  have he : A.det = D.det := LinearMap.det_toMatrix _ _
  have hx (i : Spatial) : A 0 i.succ = 0 := by
    simp [A,LinearMap.toMatrix_apply,repr_zero,Region.basis_succ,h]
  have ht : A 0 0 = 1 := by
    simp [A,LinearMap.toMatrix_apply,repr_zero,Region.basis_zero,h]
  have hs : A.submatrix Fin.succ Fin.succ =
      Cuts.FaceDensity.matrix (fun i => (proj.comp (D.comp spatial)) (axis i)) := by
    ext i j
    simp only [A,Matrix.submatrix_apply,LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe,
      repr_succ,Region.basis_succ]
    rfl
  rw [← he,Cuts.FaceDensity.det_first A hx,ht,one_mul,hs,Cuts.FaceDensity.det_matrix]

theorem timeChange_det (l : ChartPoint →L[ℝ] ℝ) : (timeChange l).det = l (1,0) := by
  let A := LinearMap.toMatrix Region.basis Region.basis (timeChange l).toLinearMap
  have he : A.det = (timeChange l).det := LinearMap.det_toMatrix _ _
  have hx (i : Spatial) : Aᵀ 0 i.succ = 0 := by
    simp [A,LinearMap.toMatrix_apply,repr_succ,Region.basis_zero,timeChange,proj]
  have ht : Aᵀ 0 0 = l (1,0) := by
    simp [A,LinearMap.toMatrix_apply,repr_zero,Region.basis_zero,timeChange]
  have hs : Aᵀ.submatrix Fin.succ Fin.succ = (1 : Matrix Spatial Spatial ℝ) := by
    ext i j
    simp [A,LinearMap.toMatrix_apply,repr_succ,Region.basis_succ,timeChange,proj,axis,
      Matrix.one_apply,eq_comm]
  rw [← he,← Matrix.det_transpose,Cuts.FaceDensity.det_first _ hx,ht,hs,Matrix.det_one,mul_one]

theorem det_level (D : ChartPoint →L[ℝ] ChartPoint) (l : ChartPoint →L[ℝ] ℝ)
    (h : ∀ u, l (D u) = u.1) (ht : |l (1,0)| = 1) :
    |D.det| = |(proj.comp (D.comp spatial)).det| := by
  have he := det_spatial ((timeChange l).comp D) h
  have hg : proj.comp (((timeChange l).comp D).comp spatial) = proj.comp (D.comp spatial) := rfl
  have hh : ((timeChange l).comp D).det = (timeChange l).det * D.det :=
    LinearMap.det_comp (timeChange l).toLinearMap D.toLinearMap
  rw [hg,hh,timeChange_det] at he
  rw [← he,abs_mul,ht,one_mul]

end Curvature.Bel.GraphInput
