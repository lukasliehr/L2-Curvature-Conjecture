import Curvature.Bel.BoundaryAlgebra.Insertion

/-!
# Product density on a null face

Lemma 19.23 (`st:bel:boundary`), part (c). The product time column
agrees with the lapse times the null generator up to a screen vector.
-/

open Module Set
noncomputable section

namespace Curvature.Bel.BoundaryAlgebra

private theorem det_three (G : Matrix Spatial Spatial ℝ) (h₁ : G 0 1 = 0) (h₂ : G 0 2 = 0) :
    G.det = G 0 0 * (G 1 1 * G 2 2 - G 1 2 * G 2 1) := by
  rw [Matrix.det_fin_three,h₁,h₂]
  ring

private theorem det_null (G : Matrix Slot Slot ℝ)
    (h₀₀ : G 0 0 = -1) (h₀₁ : G 0 1 = -1) (h₀₂ : G 0 2 = 0) (h₀₃ : G 0 3 = 0)
    (h₁₀ : G 1 0 = -1) (h₁₁ : G 1 1 = 0) (h₁₂ : G 1 2 = 0) (h₁₃ : G 1 3 = 0) :
    G.det = -(G 2 2 * G 3 3 - G 2 3 * G 3 2) := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,h₀₀,h₀₁,h₀₂,h₀₃,
    det_three (G.submatrix Fin.succ (0 : Slot).succAbove) h₁₂ h₁₃,
    det_three (G.submatrix Fin.succ (1 : Slot).succAbove) h₁₂ h₁₃]
  norm_num [Matrix.submatrix_apply,h₁₀,h₁₁]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V ≃ₗ[ℝ] Dual ℝ V)

theorem weight_swap (hd : finrank ℝ V = 4) [FiniteDimensional ℝ V] (T X Y Z : V) :
    weight L T ![X,Y,Z] = weight L X ![T,Y,Z] := by
  let o := (basisOfDim hd).orientation
  have he : (Fin.cons X ![T,Y,Z] : Slot → V) ∘ Equiv.swap 0 1 = Fin.cons T ![X,Y,Z] := by
    funext a; fin_cases a <;> rfl
  rw [weight_eq L o hd,weight_eq L o hd,← he,
    (volume L o).map_swap _ (by decide : (0 : Slot) ≠ 1),abs_neg]

variable [FiniteDimensional ℝ V]

theorem weight_null (hd : finrank ℝ V = 4) (T W U Y Z : V) (n : ℝ)
    (ht : L T T = -1) (hw : L W W = 0) (htw : L T W = -1)
    (hty : L T Y = 0) (htz : L T Z = 0) (hwy : L W Y = 0) (hwz : L W Z = 0)
    (hs : ∀ a b, L a b = L b a) (hn : 0 < n)
    (hu : U - n • W ∈ Submodule.span ℝ ({Y,Z} : Set V))
    (hdet : 0 ≤ (Matrix.of fun i j : Fin 2 => L (![Y,Z] i) (![Y,Z] j)).det) :
    weight L T ![U,Y,Z] = n * Real.sqrt (Matrix.of fun i j : Fin 2 => L (![Y,Z] i) (![Y,Z] j)).det := by
  have hc : weight L U ![T,Y,Z] = weight L (n • W) ![T,Y,Z] := by
    let o := (basisOfDim hd).orientation
    have hh : ({Y,Z} : Set V) ⊆ range ![T,Y,Z] := by
      rintro x (rfl | hx)
      · exact ⟨1,rfl⟩
      · exact ⟨2,(mem_singleton_iff.mp hx).symm⟩
    have he := LinearMap.mem_ker.mp (insertion_tangent L o ![T,Y,Z] (Submodule.span_mono hh hu))
    rw [map_sub,sub_eq_zero] at he
    rw [weight_eq L o hd,weight_eq L o hd]
    exact congrArg abs he
  rw [weight_swap L hd,hc,weight_smul L hd,abs_of_pos hn,weight_swap L hd]
  let u : Slot → V := Fin.cons T ![W,Y,Z]
  have he := det_null (Matrix.of fun i j => L (u i) (u j)) ht htw hty htz
    ((hs W T).trans htw) hw hwy hwz
  change n * Real.sqrt |(Matrix.of fun i j => L (u i) (u j)).det| = _
  let B := Matrix.of fun i j : Fin 2 => L (![Y,Z] i) (![Y,Z] j)
  rw [he,abs_neg]
  change n * Real.sqrt |B 0 0 * B 1 1 - B 0 1 * B 1 0| = _
  rw [← Matrix.det_fin_two B,abs_of_nonneg hdet]

end Curvature.Bel.BoundaryAlgebra
