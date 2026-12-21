import Curvature.Bel.Cuts.Data.Level
import Curvature.LinearAlgebra.Inertia

/-!
# The Gram determinant of the tangential columns

For `st:fd021-1:face-density` replace the first column by the
Euclidean gradient. Pair this new array first with the original
array and then with itself. Both determinants expand along a
single entry, leaving the same tangential minor.
-/

open Filter MeasureTheory Set Matrix Module
open scoped Matrix RealInnerProductSpace ContDiff Topology
noncomputable section

namespace Curvature.Bel.Cuts.FaceDensity

open Sobolev (Domain axis)
variable {n : ℕ}

def matrix (v : Fin n → Domain n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v j i

theorem product_entry (u v : Fin n → Domain n) (i j : Fin n) :
    ((matrix u)ᵀ * matrix v) i j = ⟪u i,v j⟫ := by
  rw [Matrix.mul_apply,Symmetric.inner_eq_dot]
  rfl

theorem det_matrix (D : Domain n →L[ℝ] Domain n) :
    (matrix fun i => D (axis i)).det = D.det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have he : matrix (fun i => D (axis i)) = LinearMap.toMatrix b b D.toLinearMap := by
    ext i j
    simp [matrix,b,LinearMap.toMatrix_apply,axis]
  rw [he,LinearMap.det_toMatrix]

def minor (v : Fin (n+1) → Domain (n+1)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪v i.succ,v j.succ⟫

theorem det_first (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hz : ∀ i : Fin n, A 0 i.succ = 0) : A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  simp [hz]

theorem det_pair (u v : Fin (n+1) → Domain (n+1))
    (h : ∀ i : Fin n, u i.succ = v i.succ)
    (hz : ∀ i : Fin n, ⟪u 0,v i.succ⟫ = 0) :
    (matrix u).det * (matrix v).det = ⟪u 0,v 0⟫ * (minor v).det := by
  have he : ((matrix u)ᵀ * matrix v).submatrix Fin.succ Fin.succ = minor v := by
    ext i j
    rw [Matrix.submatrix_apply,product_entry,h]
    rfl
  rw [← Matrix.det_transpose (matrix u),← Matrix.det_mul,
    det_first _ (by intro i; rw [product_entry,hz]),he,product_entry]

theorem determinant (D : Domain (n+1) →L[ℝ] Domain (n+1)) (G : Domain (n+1))
    (h : ∀ v, ⟪G,D v⟫ = v 0) (hg : 0 < ‖G‖)
    (hp : 0 < (minor fun i => D (axis i)).det) :
    |D.det| = Real.sqrt (minor fun i => D (axis i)).det / ‖G‖ := by
  let v : Fin (n+1) → Domain (n+1) := fun i => D (axis i)
  let u := Fin.cons (α := fun _ : Fin (n+1) => Domain (n+1)) G (fun i => v i.succ)
  have he (i : Fin n) : u i.succ = v i.succ := by simp [u]
  have hz (i : Fin n) : ⟪u 0,v i.succ⟫ = 0 := by
    change ⟪G,D (axis i.succ)⟫ = _
    rw [h]
    simp [axis]
  have h₀ : ⟪u 0,v 0⟫ = 1 := by
    change ⟪G,D (axis 0)⟫ = _
    rw [h]
    simp [axis]
  have hc : minor u = minor v := by
    ext i j
    simp only [minor,Matrix.of_apply,he]
  have h₁ := det_pair u v he hz
  have h₂ := det_pair u u (fun _ => rfl) (fun i => by rw [he]; exact hz i)
  rw [h₀,one_mul,show (matrix v).det = D.det from det_matrix D] at h₁
  rw [hc,real_inner_self_eq_norm_sq,show u 0 = G from rfl,← sq] at h₂
  rw [eq_div_iff hg.ne']
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hp.le,mul_pow,sq_abs]
  apply mul_right_cancel₀ hp.ne'
  change D.det^2 * ‖G‖^2 * (minor v).det = (minor v).det * (minor v).det
  calc
    _ = D.det^2 * (matrix u).det^2 := by rw [h₂,mul_assoc]
    _ = _ := by rw [← h₁]; ring

end Curvature.Bel.Cuts.FaceDensity
