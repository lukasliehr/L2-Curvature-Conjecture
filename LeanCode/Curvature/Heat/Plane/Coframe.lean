import Curvature.Heat.Plane.Metric

/-!
# Smooth orthonormal covector coordinates

For Definition 22.10 (`st:heat-a:plane`), use the triangular factor of
the positive metric in the specified chart. Both the orthonormalization
and its inverse are smooth, including when the eigenvalues coincide.
-/

open Matrix
open scoped ContDiff Matrix Real
noncomputable section

namespace Curvature.Heat.Plane

private theorem det_smooth {A : X → Mat}
    (h : ∀ i j, ContDiff ℝ ∞ fun x => A x i j) :
    ContDiff ℝ ∞ fun x => (A x).det := by
  simp only [Matrix.det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

private theorem inv_smooth {A : X → Mat}
    (h : ∀ i j, ContDiff ℝ ∞ fun x => A x i j)
    (hu : ∀ x, (A x).det ≠ 0) (i j : Fin 2) :
    ContDiff ℝ ∞ fun x => (A x)⁻¹ i j := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  refine ((det_smooth h).inv hu).mul ?_
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h 1 1
  · exact (h 0 1).neg
  · exact (h 1 0).neg
  · exact h 0 0

namespace Comparable

variable {c : ℝ} (P : Comparable c)

/-- Transform orthonormal covector entries to coordinate entries. -/
def coframe (x : X) : Mat :=
  !![√(P.matrix x 0 0), 0; P.matrix x 1 0 / √(P.matrix x 0 0), P.ρ x / √(P.matrix x 0 0)]

/-- Transform coordinate entries to orthonormal covector entries. -/
def read (x : X) : Mat := (P.coframe x)⁻¹

theorem pivot_pos (x : X) : 0 < P.matrix x 0 0 :=
  P.positive x (Sobolev.axis 0) (norm_pos_iff.mp (by simp))

theorem coframe_det (x : X) : (P.coframe x).det = P.ρ x := by
  have ha := (Real.sqrt_pos.mpr (P.pivot_pos x)).ne'
  simp only [coframe,det_fin_two_of,zero_mul,sub_zero]
  field_simp

theorem coframe_smooth (i j : Fin 2) : ContDiff ℝ ∞ fun x => P.coframe x i j := by
  have h := (P.matrix_smooth 0 0).sqrt (fun x => (P.pivot_pos x).ne')
  have hn := fun x => (Real.sqrt_pos.mpr (P.pivot_pos x)).ne'
  fin_cases i <;> fin_cases j
  · exact h
  · exact contDiff_const
  · exact (P.matrix_smooth 1 0).div h hn
  · exact P.density_smooth.div h hn

theorem read_smooth (i j : Fin 2) : ContDiff ℝ ∞ fun x => P.read x i j :=
  inv_smooth P.coframe_smooth (fun x => (P.coframe_det x).trans_ne (P.density_pos x).ne') i j

theorem inverse_smooth (i j : Fin 2) : ContDiff ℝ ∞ fun x => (P.matrix x)⁻¹ i j :=
  inv_smooth P.matrix_smooth (fun x => (P.det_pos x).ne') i j

theorem read_coframe (x : X) : P.read x * P.coframe x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    ((P.coframe_det x).trans_ne (P.density_pos x).ne'))

theorem coframe_read (x : X) : P.coframe x * P.read x = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    ((P.coframe_det x).trans_ne (P.density_pos x).ne'))

private theorem factor {a b d r : ℝ} (ha : 0 < a) (hr : r ^ 2 = a * d - b * b) :
    let S : Mat := !![√a, 0; b / √a, r / √a]
    S * Sᵀ = !![a, b; b, d] := by
  have h := (Real.sqrt_pos.mpr ha).ne'
  have he := Real.sq_sqrt ha.le
  intro S
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,S]
  · nlinarith
  · field_simp
  · field_simp
  · field_simp
    nlinarith

theorem coframe_gram (x : X) : P.coframe x * (P.coframe x)ᵀ = P.matrix x := by
  have he := P.density_sq x
  rw [Matrix.det_fin_two,(P.matrix_symm x).apply 1 0] at he
  refine (factor (P.pivot_pos x) he).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (P.matrix_symm x).apply 0 1

/-- The factor on covectors gives precisely the inverse metric. -/
theorem read_gram (x : X) : (P.read x)ᵀ * P.read x = (P.matrix x)⁻¹ := by
  rw [← P.coframe_gram x,Matrix.mul_inv_rev,read,Matrix.transpose_nonsing_inv]

end Comparable
end Curvature.Heat.Plane
