import Curvature.Tensor.Commutation.Infinitesimal

/-!
# Curvature action in an arbitrary basis

The output slots carry the positive action of the curvature endomorphism
and the input slots its negative action. All changes of basis use the
full matrix on words of indices, with no restriction on either rank.
-/

open Filter Module Finset
open scoped Topology

noncomputable section

namespace Curvature.Tensor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {r s : ℕ}

def curvatureAction (A : Matrix ι ι ℝ) (W : Entries ι r s) : Entries ι r s :=
  infinitesimal r A * W - W * infinitesimal s A

theorem curvatureAction_apply (A : Matrix ι ι ℝ) (W : Entries ι r s)
    (I : Fin r → ι) (J : Fin s → ι) :
    curvatureAction A W I J =
      (∑ i, ∑ k, A (I i) k * W (Function.update I i k) J) -
      ∑ j, ∑ k, A k (J j) * W I (Function.update J j k) := by
  rw [curvatureAction, Matrix.sub_apply, upper_action, lower_action]

/-- Entrywise differentiation of the corrected derivative in one direction. -/
theorem MatrixJet.connection {P : ℝ → Matrix ι ι ℝ} {Γ Γ' : Matrix ι ι ℝ}
    {X Y : ℝ → Entries ι r s} {W W' D D' : Entries ι r s}
    (hP : MatrixJet P Γ Γ') (hX : MatrixJet X W W') (hY : MatrixJet Y D D') :
    MatrixJet (fun t => Tensor.covar (P t) (X t) (Y t)) (Tensor.covar Γ W D)
      (D' + (Tensor.infinitesimal r Γ' * W + Tensor.infinitesimal r Γ * W') -
        (W' * Tensor.infinitesimal s Γ + W * Tensor.infinitesimal s Γ')) :=
  (hY.add ((hP.infinitesimal r).mul hX)).sub (hX.mul (hP.infinitesimal s))

/-- The two ordinary mixed derivatives agree. The terms involving a
single derivative of the tensor cancel as well. -/
theorem covar_commutator (Γ Δ dΔ dΓ : Matrix ι ι ℝ) (W P Q H : Entries ι r s) :
    covar Γ (covar Δ W Q)
      (H + (infinitesimal r dΔ * W + infinitesimal r Δ * P) -
        (P * infinitesimal s Δ + W * infinitesimal s dΔ)) -
    covar Δ (covar Γ W P)
      (H + (infinitesimal r dΓ * W + infinitesimal r Γ * Q) -
        (Q * infinitesimal s Γ + W * infinitesimal s dΓ)) =
      curvatureAction (dΔ - dΓ + (Γ * Δ - Δ * Γ)) W := by
  simp only [covar, curvatureAction, infinitesimal_add, infinitesimal_commutator,
    infinitesimal_sub _ dΔ dΓ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]
  abel

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def componentArray (b : Basis ι ℝ V) (W : Tensor V r s) : Entries ι r s :=
  Matrix.of fun I J => components b r s W (I, J)

theorem componentArray_sub (b : Basis ι ℝ V) (W Z : Tensor V r s) :
    componentArray b (W - Z) = componentArray b W - componentArray b Z := by
  ext I J
  simp [componentArray]

theorem componentArray_transition (b : Basis ι ℝ V) (e : Basis κ ℝ V) (W : Tensor V r s) :
    componentArray e W = powerMatrix r (transition b e) *
      componentArray b W * powerMatrix s (transition e b) := by
  ext I J
  simp only [Matrix.mul_apply, Finset.sum_mul, componentArray, powerMatrix, Matrix.of_apply]
  rw [components_transition b e, Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem matrix_intertwine (b : Basis ι ℝ V) (e : Basis κ ℝ V) (L : Module.End ℝ V) :
    transition b e * LinearMap.toMatrix b b L =
      LinearMap.toMatrix e e L * transition b e := by
  ext i j
  simp only [Matrix.mul_apply, transition_apply, LinearMap.toMatrix_apply, Basis.dualBasis_apply]
  simpa only [LinearMap.comp_apply, Basis.dualBasis_apply] using (evaluation_sum b (e.dualBasis i) (L (b j))).trans
    (evaluation_sum e ((e.dualBasis i).comp L) (b j)).symm

/-- An endomorphism action in one basis is the same action in every basis. -/
theorem curvatureAction_transfer (b : Basis ι ℝ V) (e : Basis κ ℝ V)
    (L : Module.End ℝ V) (W Z : Tensor V r s)
    (h : componentArray b Z = curvatureAction (LinearMap.toMatrix b b L) (componentArray b W)) :
    componentArray e Z = curvatureAction (LinearMap.toMatrix e e L) (componentArray e W) := by
  have hu := infinitesimal_intertwine r (matrix_intertwine b e L)
  have hl := infinitesimal_intertwine s (matrix_intertwine e b L)
  rw [componentArray_transition b e Z, componentArray_transition b e W, h]
  unfold curvatureAction
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hu]
  simp only [Matrix.mul_assoc, hl]

end Curvature.Tensor
