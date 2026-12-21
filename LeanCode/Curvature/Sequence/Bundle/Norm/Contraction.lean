import Curvature.Sequence.Bundle.Norm.Product

/-!
# Arbitrary basis formula and the actual inner product space

In a coordinate basis every matched argument contributes one inverse
Gram matrix. The induced normed-group and inner-product structures
are local so the same space of forms works with different metrics.

See `st:sequence:bundle-setting`.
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

abbrev formGroup (b : Basis ι ℝ E) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (i : ℕ) : NormedAddCommGroup (Form E V i) :=
  NormedAddCommGroup.induced _ _ (values b) (values_injective b)

abbrev formInner (b : Basis ι ℝ E) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (i : ℕ) :
    letI := formGroup b V i
    InnerProductSpace ℝ (Form E V i) :=
  InnerProductSpace.induced (𝕜 := ℝ) (values (V := V) (i := i) b)

theorem form_inner (U W : Form E V i) :
    letI := formGroup b V i
    letI := formInner b V i
    ⟪U,W⟫ = formPair b U W ∧ ‖U‖ = formNorm b U := ⟨rfl,rfl⟩

/-- At order one this is the same fibre length as in the bundle current. -/
theorem one_length {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    (e : OrthonormalBasis ι ℝ T) (L : T →ₗ[ℝ] V) (U : Form T V 1)
    (hu : ∀ v, U (fun _ => v) = L v) : formNorm e.toBasis U = Current.mapLength e L := by
  apply (sq_eq_sq₀ (formNorm_nonneg _) (Current.mapLength_nonneg _ _)).mp
  rw [← formPair_self,formPair_succ,Current.mapLength,Current.length_sq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [formPair_zero,MultilinearMap.curryLeft_apply]
  have he : (Fin.cons (e.toBasis j) (Fin.elim0 : Fin 0 → T) : Fin 1 → T) = fun _ => e j := by
    funext a
    rw [show a = 0 by omega]
    rfl
  rw [he,hu,real_inner_self_eq_norm_sq]

variable [DecidableEq ι] [DecidableEq κ]

theorem formPair_contract (hb : OrthoFrame g b) (c : Basis κ ℝ E) (U W : Form E V i) :
    formPair b U W =
      ∑ a : Fin i → κ, ∑ d : Fin i → κ,
        (∏ k, (LinearMap.BilinForm.toMatrix c g)⁻¹ (a k) (d k)) * ⟪U (c ∘ a),W (c ∘ d)⟫ := by
  conv_lhs => rw [elementary_expansion c U,elementary_expansion c W]
  rw [map_sum (formPair b),LinearMap.sum_apply,hb.inverse_gram c]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => by
    rw [formPair_elementary_sum]
    rfl

end Curvature.Sequence.Bundle
