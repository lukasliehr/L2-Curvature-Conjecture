import Curvature.DivCurl.Notation.Components
import Curvature.Tensor.Metric

/-!
# The current as contractions of two tensors

For Corollary 135.9 (`lem:divcurl:spacetime`) pair the two slots of the
raised second form with slots zero and two of its derivative. No symmetry
of either argument is needed to evaluate this bilinear operation.
-/

open Module

noncomputable section

namespace Curvature.DivCurl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def raiseBoth (L : V ≃ₗ[ℝ] Dual ℝ V) (k : Tensor V 0 2) : Tensor V 2 0 :=
  (Tensor.lower L 1 0).symm ((Tensor.lower L 0 0).symm k)

def pointCurrent (L : V ≃ₗ[ℝ] Dual ℝ V) (k : Tensor V 0 2) (D : Tensor V 0 3) : Tensor V 1 0 :=
  let T : Tensor V 2 3 := Tensor.product (r := 2) (s := 0) (r' := 0) (s' := 3) (raiseBoth L k) D
  let C : Tensor V 1 2 := Tensor.contract 0 0 T
  (Tensor.lower L 0 0).symm (Tensor.contract 0 1 C)

variable {r s : ℕ}

theorem raise_ortho (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (b : Basis Spatial ℝ V) (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (i : Fin (r + 1)) (j : Fin (s + 1)) (F : Tensor V r (s + 1))
    (I : Fin r → Spatial) (J : Fin s → Spatial) (k : Spatial) :
    Tensor.components b (r + 1) s ((Tensor.lower L i j).symm F)
      (i.insertNth (α := fun _ => Spatial) k I, J) =
    Tensor.components b r (s + 1) F (I, j.insertNth (α := fun _ => Spatial) k J) := by
  have he : (Matrix.of fun a c => L (b a) (b c)) = 1 := by
    ext a c
    rw [Matrix.of_apply, hb, Matrix.one_apply]
  rw [Tensor.raise_components b L hs, he, inv_one]
  simp [Matrix.one_apply]

private theorem insert₀ (a : Spatial) :
    Fin.insertNth (α := fun _ : Fin 1 => Spatial) 0 a Fin.elim0 = ![a] := by
  funext i
  fin_cases i
  rfl

private theorem insert₀₁ (a b : Spatial) :
    Fin.insertNth (α := fun _ : Fin 2 => Spatial) 0 a ![b] = ![a,b] := by
  funext i
  fin_cases i <;> rfl

private theorem insert₁ (a b : Spatial) :
    Fin.insertNth (α := fun _ : Fin 2 => Spatial) 1 b ![a] = ![a,b] := by
  funext i
  fin_cases i <;> rfl

private theorem insert₀₂ (a b c : Spatial) :
    Fin.insertNth (α := fun _ : Fin 3 => Spatial) 0 a ![b,c] = ![a,b,c] := by
  funext i
  fin_cases i <;> rfl

theorem raiseBoth_components (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (b : Basis Spatial ℝ V) (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (k : Tensor V 0 2) (i j : Spatial) :
    Tensor.components b 2 0 (raiseBoth L k) (![i, j], Fin.elim0) = tensorBlock b k i j := by
  have h₁ := raise_ortho L hs b hb 0 0 k Fin.elim0 ![j] i
  have h₂ := raise_ortho L hs b hb (1 : Fin 2) 0 ((Tensor.lower L 0 0).symm k)
    ![i] Fin.elim0 j
  rw [insert₀, insert₀₁] at h₁
  rw [insert₁, insert₀] at h₂
  exact h₂.trans h₁

set_option maxRecDepth 8192 in
theorem pointCurrent_components (L : V ≃ₗ[ℝ] Dual ℝ V) (hs : ∀ u v, L u v = L v u)
    (b : Basis Spatial ℝ V) (hb : ∀ i j, L (b i) (b j) = if i = j then 1 else 0)
    (k : Tensor V 0 2) (D : Tensor V 0 3) (i : Spatial) :
    Tensor.components b 1 0 (pointCurrent L k D) (![i], Fin.elim0) =
      ∑ j, ∑ l, tensorBlock b k j l * tensorThree b D j i l := by
  let T : Tensor V 2 3 := Tensor.product (r := 2) (s := 0) (r' := 0) (s' := 3) (raiseBoth L k) D
  have h := raise_ortho L hs b hb (0 : Fin 1) (0 : Fin 1)
    (Tensor.contract 0 1 (Tensor.contract 0 0 T)) Fin.elim0 Fin.elim0 i
  simp only [insert₀] at h
  unfold pointCurrent
  refine h.trans ?_
  rw [Tensor.contract_components, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Tensor.contract_components, insert₀, insert₁]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := Tensor.product_components b (raiseBoth L k) D ![j, l] Fin.elim0 Fin.elim0 ![j, i, l]
  rw [raiseBoth_components L hs b hb] at e
  rw [insert₀₁, insert₀₂]
  have hL : Fin.append ![j, l] (Fin.elim0 : Fin 0 → Spatial) = ![j,l] := by
    funext a
    fin_cases a <;> rfl
  have hR : Fin.append (Fin.elim0 : Fin 0 → Spatial) ![j, i, l] = ![j,i,l] := by
    funext a
    fin_cases a <;> rfl
  rw [hL, hR] at e
  exact e

end Curvature.DivCurl
