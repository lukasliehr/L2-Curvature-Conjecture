import Curvature.Geometry.Observer
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Basis-independent contractions of covariant tensors

The observer or spatial metric is positive. Its inverse matrix occurs once per
paired slot. An orthonormal frame reduces this double sum to a single sum.
The empty index tuple and empty product cover rank zero.
-/

open Module

noncomputable section

namespace Curvature.Observer

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : LinearMap.BilinForm ℝ E} {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {b : Basis ι ℝ E} {q : ℕ}

theorem OrthoFrame.inverse_gram (hb : OrthoFrame g b) (c : Basis κ ℝ E) :
    (LinearMap.BilinForm.toMatrix c g)⁻¹ =
      Matrix.of (fun i j => ∑ a, c.repr (b a) i * c.repr (b a) j) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [LinearMap.BilinForm.toMatrix_apply, Matrix.of_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h (a : ι) :
      ∑ k, g (c i) (c k) * c.repr (b a) k = b.repr (c i) a := by
    rw [← hb.coord]
    calc
      _ = g (c i) (∑ k, c.repr (b a) k • c k) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = _ := by rw [c.sum_repr]
  simp_rw [← Finset.sum_mul, h]
  calc
    _ = c.coord j (∑ a, b.repr (c i) a • b a) := by
      simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
    _ = _ := by rw [b.sum_repr]; simp [Finsupp.single_apply]

omit [DecidableEq κ] in
/-- Expand a covariant tensor in an arbitrary basis. -/
theorem expand (A : MultilinearMap ℝ (fun _ : Fin q => E) ℝ)
    (c : Basis κ ℝ E) (v : Fin q → E) :
    A v = ∑ I : Fin q → κ, A (fun i => c (I i)) * ∏ i, c.repr (v i) (I i) := by
  have he : v = fun i => ∑ j, c.repr (v i) j • c j := funext fun _ => (c.sum_repr _).symm
  conv_lhs => rw [he]
  rw [A.map_sum (fun i j => c.repr (v i) j • c j)]
  apply Finset.sum_congr rfl
  intro I _
  rw [A.map_smul_univ (fun i => c.repr (v i) (I i)) (fun i => c (I i)), smul_eq_mul, mul_comm]

/-- Contract two covariant tensors in the basis `c` using one inverse metric
matrix per corresponding pair of slots. -/
def contract (g : LinearMap.BilinForm ℝ E) (c : Basis κ ℝ E)
    (A B : MultilinearMap ℝ (fun _ : Fin q => E) ℝ) : ℝ :=
  ∑ I : Fin q → κ, ∑ J : Fin q → κ,
    A (fun i => c (I i)) * B (fun i => c (J i)) *
    ∏ i, (LinearMap.BilinForm.toMatrix c g)⁻¹ (I i) (J i)

/-- The contraction in an arbitrary basis agrees with the component pairing in
a given orthonormal frame. -/
theorem OrthoFrame.contract_eq_sum (hb : OrthoFrame g b) (c : Basis κ ℝ E)
    (A B : MultilinearMap ℝ (fun _ : Fin q => E) ℝ) :
    contract g c A B =
      ∑ D : Fin q → ι, A (fun i => b (D i)) * B (fun i => b (D i)) := by
  unfold contract
  rw [hb.inverse_gram c]
  simp only [Matrix.of_apply]
  conv_rhs =>
    enter [2, D]
    rw [expand A c, expand B c, Finset.sum_mul]
    enter [2, I]
    rw [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun (D : Fin q → ι) (I : Fin q → κ) =>
    ∑ J : Fin q → κ, A (fun i => c (I i)) * (∏ i, c.repr (b (D i)) (I i)) *
      (B (fun i => c (J i)) * ∏ i, c.repr (b (D i)) (J i)))]
  apply Finset.sum_congr rfl
  intro I _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [Fintype.prod_sum (fun i a => c.repr (b a) (I i) * c.repr (b a) (J i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D _
  rw [Finset.prod_mul_distrib]
  ring

theorem OrthoFrame.contract_eq_sq (hb : OrthoFrame g b) (c : Basis κ ℝ E)
    (A : MultilinearMap ℝ (fun _ : Fin q => E) ℝ) :
    contract g c A A = ∑ D : Fin q → ι, A (fun i => b (D i)) ^ 2 := by
  simp only [hb.contract_eq_sum, sq]

theorem OrthoFrame.contract_nonneg (hb : OrthoFrame g b) (c : Basis κ ℝ E)
    (A : MultilinearMap ℝ (fun _ : Fin q => E) ℝ) : 0 ≤ contract g c A A := by
  rw [hb.contract_eq_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem OrthoFrame.contract_eq {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (hb : OrthoFrame g b) (c : Basis κ ℝ E) (c' : Basis κ' ℝ E)
    (A B : MultilinearMap ℝ (fun _ : Fin q => E) ℝ) :
    contract g c A B = contract g c' A B := by
  rw [hb.contract_eq_sum c, hb.contract_eq_sum c']

variable {F : Type*} [AddCommGroup F] [Module ℝ F]
    {h : LinearMap.BilinForm ℝ F} {P : E ≃ₗ[ℝ] F}

omit [Fintype ι] in
/-- Orthonormality transports along a linear isometry. -/
theorem OrthoFrame.map (hb : OrthoFrame g b) (hP : ∀ u v, g u v = h (P u) (P v)) :
    OrthoFrame h (b.map P) := by
  intro i j
  rw [Basis.map_apply, Basis.map_apply, ← hP, hb]

/-- Pullbacks preserve the full contraction, even when the two arbitrary coordinate
bases are unrelated. -/
theorem OrthoFrame.contract_map {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (hb : OrthoFrame g b) (hP : ∀ u v, g u v = h (P u) (P v))
    (c : Basis κ ℝ E) (d : Basis κ' ℝ F)
    {A : MultilinearMap ℝ (fun _ : Fin q => E) ℝ}
    {B : MultilinearMap ℝ (fun _ : Fin q => F) ℝ}
    (hA : ∀ v, A v = B (fun i => P (v i))) :
    contract g c A A = contract h d B B := by
  rw [hb.contract_eq_sq, (hb.map hP).contract_eq_sq]
  exact Finset.sum_congr rfl fun D _ => congrArg (· ^ 2) (hA (fun i => b (D i)))

/-- The observer contraction transforms with the transported observer. -/
theorem LorentzFrame.observer_contract_map {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    {t : ι} {T : E} (hb : LorentzFrame g b t)
    (hs : ∀ u v, g u v = g v u) (hT : g T T = -1)
    (hP : ∀ u v, g u v = h (P u) (P v))
    (c : Basis κ ℝ E) (d : Basis κ' ℝ F)
    {A : MultilinearMap ℝ (fun _ : Fin q => E) ℝ}
    {B : MultilinearMap ℝ (fun _ : Fin q => F) ℝ}
    (hA : ∀ v, A v = B (fun i => P (v i))) :
    contract (form g T) c A A = contract (form h (P T)) d B B := by
  obtain ⟨b', rfl, hb'⟩ := hb.adapt hs hT
  apply hb'.ortho.contract_map (P := P) _ c d hA
  intro u v
  rw [form_apply, form_apply, hP, hP, hP]

end Curvature.Observer
