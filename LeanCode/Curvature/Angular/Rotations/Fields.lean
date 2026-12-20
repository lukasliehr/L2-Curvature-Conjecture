import Curvature.Angular.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The infinitesimal rotations of the sphere

The vector and length formulas of Lemma 80.61 (`st:angular:rotations`).
The auxiliary path of orthogonal maps is parametrized by the angle, so
its derivative at zero is exactly the indicated rotation field.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace Curvature.Angular

/-- The three vectors `eᵢ × z` in positive cyclic order. -/
def V (i : Fin 3) (z : Space) : Space :=
  ![!₂[0, -z 2, z 1], !₂[z 2, 0, -z 0], !₂[-z 1, z 0, 0]] i

theorem V_add (i : Fin 3) (z w : Space) : V i (z + w) = V i z + V i w := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [V, add_comm]

theorem V_smul (i : Fin 3) (a : ℝ) (z : Space) : V i (a • z) = a • V i z := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [V]

theorem V_skew (i : Fin 3) (z w : Space) : ⟪V i z, w⟫ = -⟪z, V i w⟫ := by
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three, V]

theorem V_tangent (i : Fin 3) (z : Space) : ⟪V i z, z⟫ = 0 := by
  have h := V_skew i z z
  rw [real_inner_comm (V i z) z] at h
  linarith

theorem sum_V_V (z : Space) : (∑ i, V i (V i z)) = (-2 : ℝ) • z := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three, V] <;> ring

theorem V_projection (z v : Space) :
    ∑ i, ⟪v, V i z⟫ • V i z = ⟪z, z⟫ • v - ⟪v, z⟫ • z := by
  ext j
  fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.real_norm_sq_eq, V] <;> ring

theorem V_energy (z : Sphere) (v : Space) :
    ∑ i, ⟪v, V i z⟫ ^ 2 = ‖v‖ ^ 2 - ⟪v, (z : Space)⟫ ^ 2 := by
  have hn := norm_eq_of_mem_sphere z
  have h := congrArg (fun w : Space => ⟪v, w⟫) (V_projection z v)
  simpa only [inner_sum, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    hn, one_pow, one_mul, sq] using h

/-- The expansion in the three rotations for a vector tangent at `z`. -/
theorem tangent_expansion (z : Sphere) (v : Space) (hv : ⟪v, (z : Space)⟫ = 0) :
    v = ∑ i, ⟪v, V i z⟫ • V i z := by
  rw [V_projection, hv, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z]
  simp

/-- Parseval identity for the same three vectors. -/
theorem tangent_energy (z : Sphere) (v : Space) (hv : ⟪v, (z : Space)⟫ = 0) :
    ‖v‖ ^ 2 = ∑ i, ⟪v, V i z⟫ ^ 2 := by
  rw [V_energy, hv, zero_pow (by decide : 2 ≠ 0), sub_zero]

/-! ## Orthogonal curves with these initial velocities -/

private def spin (i : Fin 3) (t : ℝ) (z : Space) : Space :=
  z + Real.sin t • V i z + (1 - Real.cos t) • V i (V i z)

private theorem norm_spin (i : Fin 3) (t : ℝ) (z : Space) : ‖spin i t z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  fin_cases i <;> simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, spin, V]
  · linear_combination (z 1 ^ 2 + z 2 ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (z 2 ^ 2 + z 0 ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (z 0 ^ 2 + z 1 ^ 2) * Real.sin_sq_add_cos_sq t

private def spinIsometry (i : Fin 3) (t : ℝ) : Space →ₗᵢ[ℝ] Space where
  toFun := spin i t
  map_add' z w := by simp only [spin, V_add, smul_add]; abel
  map_smul' a z := by
    simp only [spin, V_smul, RingHom.id_apply, smul_add]
    rw [smul_comm (Real.sin t) a, smul_comm (1 - Real.cos t) a]
  norm_map' := norm_spin i t

/-- An orthogonal path through the identity with initial velocity `V i`. -/
def rotation (i : Fin 3) (t : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.ofSurjective (spinIsometry i t)
    ((LinearMap.injective_iff_surjective (f := (spinIsometry i t).toLinearMap)).mp
      (spinIsometry i t).injective)

theorem rotation_apply (i : Fin 3) (t : ℝ) (z : Space) :
    rotation i t z = z + Real.sin t • V i z + (1 - Real.cos t) • V i (V i z) := rfl

@[simp] theorem rotation_zero (i : Fin 3) (z : Space) : rotation i 0 z = z := by
  simp [rotation_apply]

theorem rotation_derivative (i : Fin 3) (z : Space) (j : Fin 3) :
    HasDerivAt (fun t => rotation i t z j) (V i z j) 0 := by
  simp only [rotation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simpa using! (((hasDerivAt_const (0 : ℝ) (z j)).add
    ((Real.hasDerivAt_sin 0).mul_const (V i z j))).add
      (((Real.hasDerivAt_cos 0).const_sub 1).mul_const (V i (V i z) j)))

end Curvature.Angular
