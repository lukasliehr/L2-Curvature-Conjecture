import Curvature.Algebra.Components
import Curvature.Geometry.Observer
import Curvature.Tensor.WeightedContractions.Trace
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Oriented Lorentz fibres and volume

Definition 19.1 (`st:bel:conventions`), (C3)–(C5). The lowering map
acts on the actual vector space. The orientation is a positive ray of
alternating forms. No frame is part of the tensor data.
-/

open Module
open scoped Matrix
noncomputable section

namespace Curvature.Bel

open Tensor Tensor.WeightedContractions

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {o : Orientation ℝ V Slot}

def entries (b : Basis Slot ℝ V) (F : Tensor V 0 4) : Components :=
  fun i j k l => components b 0 4 F (Fin.elim0, ![i,j,k,l])

theorem entries_ext (b : Basis Slot ℝ V) {F G : Tensor V 0 4}
    (h : ∀ i j k l, entries b F i j k l = entries b G i j k l) : F = G := by
  apply (components b 0 4).injective
  funext ⟨I,J⟩
  rw [show I = Fin.elim0 from Subsingleton.elim _ _,
    show J = ![J 0,J 1,J 2,J 3] by funext a; fin_cases a <;> rfl]
  exact h _ _ _ _

theorem entries_injective (b : Basis Slot ℝ V) : Function.Injective (entries b) := by
  intro F G h
  exact entries_ext b (by rw [h]; intros; rfl)

@[simp] theorem entries_add (b : Basis Slot ℝ V) (F G : Tensor V 0 4) :
    entries b (F + G) = entries b F + entries b G := by
  funext i j k l
  simp [entries]

@[simp] theorem entries_neg (b : Basis Slot ℝ V) (F : Tensor V 0 4) :
    entries b (-F) = -entries b F := by
  funext i j k l
  simp [entries]

@[simp] theorem entries_smul (b : Basis Slot ℝ V) (t : ℝ) (F : Tensor V 0 4) :
    entries b (t • F) = t • entries b F := by
  funext i j k l
  simp [entries]

@[simp] theorem entries_zero (b : Basis Slot ℝ V) :
    entries b 0 = 0 := by
  funext i j k l
  simp [entries]

/-- Every diagonal and inverse-metric sign will be the one used in the
finite Cartan calculation. -/
theorem gram_eq (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    (Matrix.of fun i j => L (b i) (b j)) = WeylArray.lorentz := by
  ext i j
  exact (hb i j).trans (Matrix.diagonal_apply WeylArray.sign i j).symm

theorem inverse_gram_eq (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    (Matrix.of fun i j => L (b i) (b j))⁻¹ = WeylArray.lorentz := by
  rw [gram_eq hb]
  apply Matrix.inv_eq_right_inv
  rw [WeylArray.lorentz,Matrix.diagonal_mul_diagonal]
  simp only [← sq,WeylArray.sign_sq,Matrix.diagonal_one]

theorem symmetric (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    ∀ x y, L x y = L y x := by
  have he : L.toLinearMap = L.toLinearMap.flip := by
    refine b.ext fun i => b.ext fun j => ?_
    change L.toLinearMap (b i) (b j) = L.toLinearMap (b j) (b i)
    rw [hb, hb]
    by_cases h : i = j
    · rw [h]
    · simp [h, Ne.symm h]
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun he x) y

def volumeIn (L : V ≃ₗ[ℝ] Dual ℝ V) (b : Basis Slot ℝ V) : AlternatingMap ℝ V ℝ Slot :=
  Real.sqrt |(LinearMap.BilinForm.toMatrix b L.toLinearMap).det| • b.det

theorem volumeIn_eq (L : V ≃ₗ[ℝ] Dual ℝ V) {c : Basis Slot ℝ V}
    (h : b.orientation = c.orientation) : volumeIn L b = volumeIn L c := by
  have hp := (b.orientation_eq_iff_det_pos c).mp h
  rw [Basis.det_apply] at hp
  unfold volumeIn
  rw [← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b c, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_transpose, b.det.eq_smul_basis_det c, smul_smul,
    Basis.det_apply]
  congr 1
  rw [show ∀ x y : ℝ, x * y * x = x^2 * y from fun x y => by ring,
    abs_mul, abs_of_nonneg (sq_nonneg (b.toMatrix c).det), Real.sqrt_mul (sq_nonneg (b.toMatrix c).det),
    Real.sqrt_sq hp.le, mul_comm]

/-- The oriented metric volume. The value in other dimensions is immaterial.
All four-dimensional applications supply a positive basis. -/
def volume (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) :
    AlternatingMap ℝ V ℝ Slot := by
  classical
  exact if h : ∃ b : Basis Slot ℝ V, b.orientation = o then volumeIn L h.choose else 0

theorem volume_eq (L : V ≃ₗ[ℝ] Dual ℝ V) (ho : b.orientation = o) :
    volume L o = volumeIn L b := by
  have h : ∃ c : Basis Slot ℝ V, c.orientation = o := ⟨b, ho⟩
  rw [volume,dif_pos h]
  exact volumeIn_eq L (h.choose_spec.trans ho.symm)

theorem volume_frame (hb : Observer.LorentzFrame L.toLinearMap b 0) (ho : b.orientation = o) :
    volume L o = b.det := by
  have hm : LinearMap.BilinForm.toMatrix b L.toLinearMap = WeylArray.lorentz := by
    rw [← gram_eq hb]
    ext i j
    exact LinearMap.BilinForm.toMatrix_apply _ _ _ _
  rw [volume_eq L ho,volumeIn,hm,WeylArray.lorentz, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num +decide [WeylArray.sign]

variable [FiniteDimensional ℝ V]

/-- Arbitrary-vector evaluation, in the slot order of the curvature tensor. -/
def value (F : Tensor V 0 4) : FourArray V :=
  fun x y z w => covariantEquiv V 4 F ![x,y,z,w]

theorem entries_apply (b : Basis Slot ℝ V) (F : Tensor V 0 4) (i j k l : Slot) :
    entries b F i j k l = value F (b i) (b j) (b k) (b l) := by
  rw [entries,components_eq_evaluate,← covariant_apply,value]
  exact congrArg (covariantEquiv V 4 F) (by funext a; fin_cases a <;> rfl)

theorem entries_permute (b : Basis Slot ℝ V) (σ : Equiv.Perm Slot)
    (F : Tensor V 0 4) (i j k l : Slot) :
    entries b (permute σ F) i j k l =
      let J := ![i,j,k,l] ∘ σ.symm
      entries b F (J 0) (J 1) (J 2) (J 3) := by
  simp only [entries,permute_components]
  exact congrArg (fun J => components b 0 4 F (Fin.elim0,J)) (by funext a; fin_cases a <;> rfl)

theorem value_permute (σ : Equiv.Perm Slot) (F : Tensor V 0 4) (x y z w : V) :
    value (permute σ F) x y z w =
      let J := ![x,y,z,w] ∘ σ.symm
      value F (J 0) (J 1) (J 2) (J 3) := by
  simp only [value,permute_apply]
  exact congrArg (covariantEquiv V 4 F) (by funext a; fin_cases a <;> rfl)

/-- Volume as an ordinary covariant tensor. -/
def volumeTensor (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) : Tensor V 0 4 :=
  (covariantEquiv V 4).symm (volume L o).toMultilinearMap

theorem volumeTensor_apply (L : V ≃ₗ[ℝ] Dual ℝ V) (o : Orientation ℝ V Slot) (x y z w : V) :
    value (volumeTensor L o) x y z w = volume L o ![x,y,z,w] := by
  rw [value,volumeTensor,LinearEquiv.apply_symm_apply]
  rfl

end Curvature.Bel
