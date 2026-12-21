import Curvature.Sequence.Bundle.Norm.Pair

/-!
# Products of one-forms and bundle values

In `st:sequence:bundle-setting` (3), the first-slot tensor product
and the elementary products use unreordered slots. The inner product
of two elementary products is the product of the dual metric pairings
and the single fibre pairing.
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

def cotensor (α : Dual ℝ E) (U : Form E V i) : Form E V (i+1) :=
  LinearMap.uncurryLeft (M := fun _ : Fin (i+1) => E) (α.smulRight U)

theorem cotensor_apply (α : Dual ℝ E) (U : Form E V i) (v : Fin (i+1) → E) :
    cotensor α U v = α (v 0) • U (Fin.tail v) := rfl

theorem cotensor_curry (α : Dual ℝ E) (U : Form E V i) (v : E) :
    (cotensor α U).curryLeft v = α v • U := rfl

theorem formPair_cotensor (α : Dual ℝ E) (U : Form E V i) (W : Form E V (i+1)) :
    formPair b (cotensor α U) W = ∑ j, α (b j) * formPair b U (W.curryLeft (b j)) := by
  rw [formPair_succ]
  simp only [cotensor_curry,map_smul,LinearMap.smul_apply,smul_eq_mul]

def elementary (α : Fin i → Dual ℝ E) (u : V) : Form E V i :=
  ((MultilinearMap.mkPiAlgebra ℝ (Fin i) ℝ).compLinearMap α).smulRight u

theorem elementary_apply (α : Fin i → Dual ℝ E) (u : V) (x : Fin i → E) :
    elementary α u x = (∏ j, α j (x j)) • u := rfl

theorem elementary_expansion (b : Basis ι ℝ E) (U : Form E V i) :
    U = ∑ j : Fin i → ι, elementary (fun k => b.coord (j k)) (U (b ∘ j)) := by
  apply MultilinearMap.ext
  intro v
  have he : v = fun k => ∑ j, b.repr (v k) j • b j := funext fun _ => (b.sum_repr _).symm
  conv_lhs => rw [he]
  rw [U.map_sum (fun k j => b.repr (v k) j • b j),sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact U.map_smul_univ (fun k => b.repr (v k) (j k)) (b ∘ j)

theorem formPair_elementary_sum (α β : Fin i → Dual ℝ E) (u w : V) :
    formPair b (elementary α u) (elementary β w) =
      (∏ k, ∑ j, α k (b j) * β k (b j)) * ⟪u,w⟫ := by
  rw [formPair_apply,Fintype.prod_sum (fun k j => α k (b j) * β k (b j)),Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [elementary_apply,elementary_apply,real_inner_smul_left,real_inner_smul_right,
    Finset.prod_mul_distrib,mul_assoc]
  rfl

variable [DecidableEq ι] {L : E ≃ₗ[ℝ] Dual ℝ E}

theorem dual_pair (hb : OrthoFrame L.toLinearMap b) (α β : Dual ℝ E) :
    (∑ j, α (b j) * β (b j)) = α (L.symm β) := by
  have he (j : ι) : b.repr (L.symm β) j = β (b j) := by
    rw [← hb.coord,LinearEquiv.coe_coe,L.apply_symm_apply]
  conv_rhs => rw [← b.sum_repr (L.symm β)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,he,mul_comm]

theorem formPair_elementary (hb : OrthoFrame L.toLinearMap b)
    (α β : Fin i → Dual ℝ E) (u w : V) :
    formPair b (elementary α u) (elementary β w) =
      (∏ k, α k (L.symm (β k))) * ⟪u,w⟫ := by
  simp only [formPair_elementary_sum,dual_pair hb]

theorem formNorm_elementary_sq (hb : OrthoFrame L.toLinearMap b)
    (α : Fin i → Dual ℝ E) (u : V) :
    formNorm b (elementary α u) ^ 2 = (∏ k, α k (L.symm (α k))) * ‖u‖ ^ 2 := by
  rw [← formPair_self,formPair_elementary hb,real_inner_self_eq_norm_sq]

theorem formPair_cotensors (hb : OrthoFrame L.toLinearMap b) (α β : Dual ℝ E)
    (U W : Form E V i) :
    formPair b (cotensor α U) (cotensor β W) = α (L.symm β) * formPair b U W := by
  rw [formPair_cotensor,← dual_pair hb,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [cotensor_curry,map_smul,smul_eq_mul,mul_assoc]

end Curvature.Sequence.Bundle
