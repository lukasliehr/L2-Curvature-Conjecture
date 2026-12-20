import Curvature.Tensor.Components
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Raising and lowering any selected slot

The linear equivalence `L` is the map from vectors to covectors given by
a nondegenerate metric. Applying `L` to a single factor and then inserting it
at the prescribed position in the other group defines a linear equivalence.
The inverse uses exactly those same two positions. No signature is required.
-/

open Module TensorProduct

noncomputable section

namespace Curvature.Tensor

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {r s : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inverse_matrix (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (hs : ∀ u v, L u v = L v u) :
    (Matrix.of fun i j => L (b i) (b j))⁻¹ =
      Matrix.of fun i j => b.dualBasis i (L.symm (b.dualBasis j)) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [evaluation_sum, hs, LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply_self]

theorem inverse_entry (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (hs : ∀ u v, L u v = L v u) (i j : ι) :
    b.dualBasis i (L.symm (b.dualBasis j)) = (Matrix.of fun i j => L (b i) (b j))⁻¹ i j := by
  rw [inverse_matrix b L hs]
  rfl

/-- Move upper slot `i` to lower slot `j`. Use the inverse equivalence to
raise the lower slot and return it to its original position. -/
def lower (L : V ≃ₗ[ℝ] Dual ℝ V) (i : Fin (r + 1)) (j : Fin (s + 1)) :
    Tensor V (r + 1) s ≃ₗ[ℝ] Tensor V r (s + 1) :=
  splitUpper V i s ≪≫ₗ TensorProduct.congr L (LinearEquiv.refl ℝ _) ≪≫ₗ
    (splitLower V r j).symm

theorem lower_elementary (L : V ≃ₗ[ℝ] Dual ℝ V) (i : Fin (r + 1)) (j : Fin (s + 1))
    (v : Fin (r + 1) → V) (w : Fin s → Dual ℝ V) :
    lower L i j (elementary v w) =
      elementary (v ∘ i.succAbove) (j.insertNth (α := fun _ => Dual ℝ V) (L (v i)) w) := by
  apply (splitLower V r j).injective
  simp [lower, splitUpper_elementary, splitLower_elementary]

theorem raise_elementary (L : V ≃ₗ[ℝ] Dual ℝ V) (i : Fin (r + 1)) (j : Fin (s + 1))
    (v : Fin r → V) (w : Fin (s + 1) → Dual ℝ V) :
    (lower L i j).symm (elementary v w) =
      elementary (i.insertNth (α := fun _ => V) (L.symm (w j)) v) (w ∘ j.succAbove) := by
  apply (splitUpper V i s).injective
  simp [lower, splitUpper_elementary, splitLower_elementary]

theorem lower_components (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (hs : ∀ u v, L u v = L v u) (i : Fin (r + 1)) (j : Fin (s + 1))
    (F : Tensor V (r + 1) s) (I : Fin r → ι) (J : Fin s → ι) (k : ι) :
    components b r (s + 1) (lower L i j F) (I, j.insertNth (α := fun _ => ι) k J) =
      ∑ a, L (b k) (b a) * components b (r + 1) s F (i.insertNth (α := fun _ => ι) a I, J) := by
  induction F using induction b with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, ha']
  | smul t a ha =>
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | elem v w =>
    rw [lower_elementary, components_elementary, Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp_apply]
    rw [hs (v i) (b k), ← evaluation_sum b (L (b k)) (v i), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [components_elementary, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ac_rfl

theorem raise_components (b : Basis ι ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V)
    (hs : ∀ u v, L u v = L v u) (i : Fin (r + 1)) (j : Fin (s + 1))
    (F : Tensor V r (s + 1)) (I : Fin r → ι) (J : Fin s → ι) (k : ι) :
    components b (r + 1) s ((lower L i j).symm F) (i.insertNth (α := fun _ => ι) k I, J) =
      ∑ a, (Matrix.of fun i j => L (b i) (b j))⁻¹ k a *
        components b r (s + 1) F (I, j.insertNth (α := fun _ => ι) a J) := by
  rw [inverse_matrix b L hs]
  induction F using induction b with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, ha, ha']
  | smul t a ha =>
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, ha, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  | elem v w =>
    have e : b.dualBasis k (L.symm (w j)) =
        ∑ a, w j (b a) * b.dualBasis k (L.symm (b.dualBasis a)) := by
      simpa only [map_sum, map_smul, smul_eq_mul, Module.Basis.dualBasis_repr]
        using congrArg (fun l => b.dualBasis k (L.symm l)) (b.dualBasis.sum_repr (w j)).symm
    rw [raise_elementary, components_elementary, Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Function.comp_apply]
    rw [e, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [components_elementary, Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Matrix.of_apply]
    ac_rfl

end Curvature.Tensor
