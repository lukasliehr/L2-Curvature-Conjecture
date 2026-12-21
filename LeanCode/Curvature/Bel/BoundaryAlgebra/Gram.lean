import Curvature.Bel.Conventions.Fibre
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Four-volume and the absolute Gram determinant

Lemma 19.23 (`st:bel:boundary`). The formula holds for every tuple,
including dependent tuples, and has no orientation in the final weight.
-/

open Module Set
open scoped Matrix
noncomputable section

namespace Curvature.Bel.BoundaryAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V) {o : Orientation ℝ V Slot}

theorem gram_matrix (b : Basis Slot ℝ V) (u : Slot → V) :
    (Matrix.of fun i j => L (u i) (u j)) =
      (b.toMatrix u)ᵀ * LinearMap.BilinForm.toMatrix b L.toLinearMap * b.toMatrix u := by
  rw [Basis.toMatrix_eq_toMatrix_constr,← LinearMap.BilinForm.toMatrix_comp]
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.comp]

theorem volume_gram {b : Basis Slot ℝ V} (ho : b.orientation = o) (u : Slot → V) :
    |volume L o u| = Real.sqrt |(Matrix.of fun i j => L (u i) (u j)).det| := by
  rw [volume_eq L ho,volumeIn,AlternatingMap.smul_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),Basis.det_apply, gram_matrix L b,Matrix.det_mul,
    Matrix.det_mul,Matrix.det_transpose]
  rw [show ∀ x y : ℝ, x * y * x = x^2 * y from fun x y => by ring,
    abs_mul,abs_of_nonneg (sq_nonneg (b.toMatrix u).det),
    Real.sqrt_mul (sq_nonneg (b.toMatrix u).det),Real.sqrt_sq_eq_abs,mul_comm]

theorem gram_pos (u : Slot → V) (hu : LinearIndependent ℝ u) (hd : finrank ℝ V = 4) :
    0 < Real.sqrt |(Matrix.of fun i j => L (u i) (u j)).det| := by
  have hc : Fintype.card Slot = finrank ℝ V := by simp [Slot,hd]
  let b := basisOfLinearIndependentOfCardEqFinrank hu hc
  have hb : ⇑b = u := coe_basisOfLinearIndependentOfCardEqFinrank hu hc
  have he : Matrix.of (fun i j => L (u i) (u j)) =
      (LinearMap.toMatrix b b.dualBasis L.toLinearMap)ᵀ := by
    ext i j
    rw [Matrix.of_apply,Matrix.transpose_apply,LinearMap.toMatrix_apply,Basis.dualBasis_repr,hb]
    rfl
  rw [he,Matrix.det_transpose]
  exact Real.sqrt_pos.mpr (abs_pos.mpr (L.isUnit_det b b.dualBasis).ne_zero)

/-- Absolute boundary density on tangent columns in their displayed order. -/
def weight (X : V) (Y : Spatial → V) : ℝ :=
  let u : Slot → V := Fin.cons X Y
  Real.sqrt |(Matrix.of fun i j => L (u i) (u j)).det|

theorem weight_pos (hd : finrank ℝ V = 4) (X : V) (Y : Spatial → V)
    (hi : LinearIndependent ℝ (Fin.cons X Y)) : 0 < weight L X Y :=
  gram_pos L _ hi hd

variable [FiniteDimensional ℝ V]

def basisOfDim (hd : finrank ℝ V = 4) : Basis Slot ℝ V :=
  (finBasis ℝ V).reindex (finCongr hd)

theorem volume_gram_dim (o : Orientation ℝ V Slot) (hd : finrank ℝ V = 4) (u : Slot → V) :
    |volume L o u| = Real.sqrt |(Matrix.of fun i j => L (u i) (u j)).det| :=
  volume_gram L ((basisOfDim hd).orientation_adjustToOrientation o) u

theorem weight_eq (o : Orientation ℝ V Slot) (hd : finrank ℝ V = 4) (X : V) (Y : Spatial → V) :
    weight L X Y = |volume L o (Fin.cons X Y)| :=
  (volume_gram_dim L o hd _).symm

end Curvature.Bel.BoundaryAlgebra
