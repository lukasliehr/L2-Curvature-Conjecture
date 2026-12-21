import Curvature.Sequence.Bundle.Basic
import Curvature.Geometry.Current.Invariant
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Inner product of vector-valued covariant tensors

Definition `st:sequence:bundle-setting` (3). All ordered tuples occur,
including the unique empty tuple. The first slot can be separated
without any symmetry hypothesis, so basis independence follows by
induction from the orthonormal trace identity.
-/

open Module
open scoped RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

open Observer (OrthoFrame)

variable {E V ι κ : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] [Fintype κ] {b : Basis ι ℝ E} {c : Basis κ ℝ E} {i : ℕ}
    {g : LinearMap.BilinForm ℝ E}

/-- Values on the full product basis, with the Hilbert sum of the
fibre inner products. -/
def values (b : Basis ι ℝ E) :
    Form E V i →ₗ[ℝ] PiLp 2 (fun _ : Fin i → ι => V) where
  toFun U := WithLp.toLp 2 fun a => U (b ∘ a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem values_apply (U : Form E V i) (a : Fin i → ι) :
    values b U a = U (b ∘ a) := rfl

omit [Fintype ι] in
theorem values_injective (b : Basis ι ℝ E) :
    Function.Injective (values (V := V) (i := i) b) := by
  intro U W he
  refine Basis.ext_multilinear (fun _ => b) fun a => ?_
  exact congrArg (fun z : PiLp 2 (fun _ : Fin i → ι => V) => z a) he

def formPair (b : Basis ι ℝ E) : LinearMap.BilinForm ℝ (Form E V i) :=
  (innerₗ (PiLp 2 (fun _ : Fin i → ι => V))).compl₁₂ (values b) (values b)

def formNorm (b : Basis ι ℝ E) (U : Form E V i) : ℝ := ‖values b U‖

theorem formPair_apply (U W : Form E V i) :
    formPair b U W = ∑ a : Fin i → ι, ⟪U (b ∘ a),W (b ∘ a)⟫ :=
  PiLp.inner_apply (𝕜 := ℝ) (values b U) (values b W)

theorem formNorm_sq (U : Form E V i) :
    formNorm b U ^ 2 = ∑ a : Fin i → ι, ‖U (b ∘ a)‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ (values b U)

theorem formNorm_nonneg (U : Form E V i) : 0 ≤ formNorm b U := norm_nonneg _

theorem formNorm_eq_zero (U : Form E V i) : formNorm b U = 0 ↔ U = 0 := by
  rw [formNorm,norm_eq_zero,map_eq_zero_iff _ (values_injective b)]

theorem formPair_self (U : Form E V i) : formPair b U U = formNorm b U ^ 2 :=
  real_inner_self_eq_norm_sq (values b U)

theorem formPair_symm (U W : Form E V i) : formPair b U W = formPair b W U :=
  real_inner_comm (values b W) (values b U)

theorem formPair_positive {U : Form E V i} (hu : U ≠ 0) : 0 < formPair b U U := by
  rw [formPair_self]
  exact sq_pos_of_ne_zero (mt (formNorm_eq_zero _).mp hu)

theorem formPair_bound (U W : Form E V i) :
    |formPair b U W| ≤ formNorm b U * formNorm b W :=
  abs_real_inner_le_norm (values b U) (values b W)

theorem formPair_zero (U W : Form E V 0) :
    formPair b U W = ⟪U Fin.elim0,W Fin.elim0⟫ := by
  rw [formPair_apply,Fintype.sum_subsingleton _ Fin.elim0]
  have he : b ∘ (Fin.elim0 : Fin 0 → ι) = Fin.elim0 := Subsingleton.elim _ _
  rw [he]

theorem formPair_succ (U W : Form E V (i+1)) :
    formPair b U W = ∑ j, formPair b (U.curryLeft (b j)) (W.curryLeft (b j)) := by
  rw [formPair_apply,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (i+1) => ι)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [formPair_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change ⟪U (b ∘ Fin.cons j a), W (b ∘ Fin.cons j a)⟫ = _
  rw [Fin.comp_cons]
  rfl

variable [DecidableEq ι] [DecidableEq κ]

theorem formPair_independent (hb : OrthoFrame g b) (hc : OrthoFrame g c) (U W : Form E V i) :
    formPair b U W = formPair c U W := by
  induction i with
  | zero => rw [formPair_zero,formPair_zero]
  | succ i ih =>
    rw [formPair_succ,formPair_succ]
    refine Eq.trans (Current.sum_diagonal hb hc
      ((formPair b).compl₁₂ U.curryLeft W.curryLeft)) ?_
    exact Finset.sum_congr rfl fun j _ => ih _ _

theorem formNorm_independent (hb : OrthoFrame g b) (hc : OrthoFrame g c) (U : Form E V i) :
    formNorm b U = formNorm c U := by
  have he := formPair_independent hb hc U U
  rw [formPair_self,formPair_self] at he
  exact (sq_eq_sq₀ (formNorm_nonneg _) (formNorm_nonneg _)).mp he

end Curvature.Sequence.Bundle
