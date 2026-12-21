import Curvature.Sequence.Bundle.Norm.Pair

/-!
# Trace over the first two covariant slots

For `st:sequence:bundle-setting` (3), the orthonormal sum contracts
the first two arguments of any vector-valued multilinear form.
In arbitrary coordinates it is precisely the inverse Gram contraction.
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

def firstTwo (U : Form E V (i+2)) : E →ₗ[ℝ] E →ₗ[ℝ] Form E V i :=
  (multilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => E) V).toLinearMap.comp U.curryLeft

theorem firstTwo_apply (U : Form E V (i+2)) (v w : E) (x : Fin i → E) :
    firstTwo U v w x = U (Fin.cons v (Fin.cons w x)) := rfl

def formTrace (b : Basis ι ℝ E) (U : Form E V (i+2)) : Form E V i :=
  ∑ j, firstTwo U (b j) (b j)

theorem formTrace_apply (U : Form E V (i+2)) (v : Fin i → E) :
    formTrace b U v = ∑ j, U (Fin.cons (b j) (Fin.cons (b j) v)) := by
  rw [formTrace,sum_apply]
  rfl

variable [DecidableEq ι] [DecidableEq κ]

theorem diagonal_contract {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hb : OrthoFrame g b) (c : Basis κ ℝ E) (L : E →ₗ[ℝ] E →ₗ[ℝ] W) :
    ∑ i, L (b i) (b i) =
      ∑ j, ∑ k, (LinearMap.BilinForm.toMatrix c g)⁻¹ j k • L (c j) (c k) := by
  have he (v : E) : L v v = ∑ j, ∑ k, (c.repr v j * c.repr v k) • L (c j) (c k) := by
    calc
      _ = L.flip v (∑ j, c.repr v j • c j) := by rw [c.sum_repr]; rfl
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        change c.repr v j • L (c j) v = _
        conv_lhs => arg 2; rw [← c.sum_repr v]
        simp only [map_sum,map_smul,Finset.smul_sum,mul_smul]
  rw [hb.inverse_gram c]
  simp only [Matrix.of_apply,Finset.sum_smul]
  conv_lhs =>
    enter [2,i]
    rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem formTrace_contract (hb : OrthoFrame g b) (c : Basis κ ℝ E) (U : Form E V (i+2)) :
    formTrace b U =
      ∑ j, ∑ k, (LinearMap.BilinForm.toMatrix c g)⁻¹ j k • firstTwo U (c j) (c k) :=
  diagonal_contract hb c (firstTwo U)

theorem formTrace_independent (hb : OrthoFrame g b) (hc : OrthoFrame g c) (U : Form E V (i+2)) :
    formTrace b U = formTrace c U := by
  rw [formTrace_contract hb c,formTrace_contract hc c]

end Curvature.Sequence.Bundle
