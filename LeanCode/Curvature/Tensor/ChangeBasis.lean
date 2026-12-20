import Curvature.Tensor.Basic
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Changes of tensor coordinates

The transition matrix sends column coordinates in the source basis to column
coordinates in the target basis. Lower slots use the reverse transition.
All formulas include empty tuples and the empty basis.
-/

open Module

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

/-- Covector evaluation by contraction of components in any basis. -/
theorem evaluation_sum (b : Basis ι ℝ V) (l : Dual ℝ V) (v : V) :
    (∑ i, l (b i) * b.dualBasis i v) = l v := by
  simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.dualBasis_apply, mul_comm]
    using congrArg l (b.sum_repr v)

/-- Matrix of the identity with different bases on the two sides. -/
def transition (b : Basis ι ℝ V) (c : Basis κ ℝ V) : Matrix κ ι ℝ :=
  Matrix.of fun a i => c.dualBasis a (b i)

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem transition_apply (b : Basis ι ℝ V) (c : Basis κ ℝ V) (a : κ) (i : ι) :
    transition b c a i = c.dualBasis a (b i) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem vector_transition (b : Basis ι ℝ V) (c : Basis κ ℝ V) (i : ι) :
    b i = ∑ a, transition b c a i • c a := by
  simp only [transition_apply, Module.Basis.dualBasis_apply, Module.Basis.sum_repr]

theorem dual_transition (b : Basis ι ℝ V) (c : Basis κ ℝ V) (a : κ) :
    c.dualBasis a = ∑ i, transition b c a i • b.dualBasis i := by
  apply b.ext
  intro i
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, transition_apply]
  exact (evaluation_sum b _ _).symm

omit [Fintype ι] [DecidableEq ι] in
theorem transition_comp (b : Basis ι ℝ V) (c : Basis κ ℝ V) (d : Basis τ ℝ V) :
    transition c d * transition b c = transition b d := by
  ext a i
  rw [Matrix.mul_apply]
  exact evaluation_sum c (d.dualBasis a) (b i)

theorem transition_id (b : Basis ι ℝ V) : transition b b = 1 := by
  ext i j
  rw [transition_apply, Module.Basis.dualBasis_apply_self, Matrix.one_apply]
  split <;> simp_all [eq_comm]

theorem transition_inv (b : Basis ι ℝ V) (c : Basis κ ℝ V) :
    transition c b * transition b c = 1 ∧ transition b c * transition c b = 1 := by
  rw [transition_comp, transition_comp, transition_id, transition_id]
  exact ⟨rfl, rfl⟩

variable {r s : ℕ}

/-- The full mixed transition formula of Lemma 10.12
(`st:geometry:tensor-operations`). -/
theorem components_transition (b : Basis ι ℝ V) (c : Basis κ ℝ V)
    (F : Tensor V r s) (A : Fin r → κ) (B : Fin s → κ) :
    components c r s F (A, B) =
      ∑ I : Fin r → ι, ∑ J : Fin s → ι,
        (∏ i, transition b c (A i) (I i)) * (∏ j, transition c b (J j) (B j)) *
        components b r s F (I, J) := by
  calc
    _ = components c r s (∑ I : Fin r → ι, ∑ J : Fin s → ι,
        components b r s F (I, J) • elementary (b ∘ I) (b.dualBasis ∘ J)) (A, B) :=
      congrArg (fun G => components c r s G (A, B)) (expansion b F)
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        components_elementary, transition_apply, Function.comp_apply, mul_comm]

/-- Chart changes on arrays compose exactly, with no choice of an intermediate frame. -/
def change (b : Basis ι ℝ V) (c : Basis κ ℝ V) (r s : ℕ) :
    (Index ι r s → ℝ) ≃ₗ[ℝ] (Index κ r s → ℝ) :=
  (components b r s).symm ≪≫ₗ components c r s

theorem change_comp (b : Basis ι ℝ V) (c : Basis κ ℝ V) (d : Basis τ ℝ V)
    (X : Index ι r s → ℝ) :
    change c d r s (change b c r s X) = change b d r s X := by simp [change]

end Curvature.Tensor
