import Curvature.Initial.LevelData

/-!
# The contracted derivative in any orthonormal frame

For part (e) of `st:initial-angular:structure`, contract the new
derivative slot with the first value slot. The remaining argument
may be any vector of the two-dimensional tangent space.
-/

open Module
noncomputable section

namespace Curvature.Initial.LocalLevels
open Tensor (covariantEquiv covariant_apply evaluate components_eq_evaluate)
open Tensor.WeightedContractions (tracePair tracePair_components)

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {L : W ≃ₗ[ℝ] Dual ℝ W} {e : Basis (Fin 2) ℝ W}
    (hs : ∀ u v, L u v = L v u) (ho : ∀ i j, L (e i) (e j) = if i = j then 1 else 0)

include hs ho in
theorem trace_three_basis (T : Tensor W 0 3) (k : Fin 2) :
    evaluate Fin.elim0 ![e k] (tracePair L T) = ∑ i, evaluate Fin.elim0 ![e i,e i,e k] T := by
  have he : (Matrix.of fun a c => L (e a) (e c)) = 1 := by
    ext i j
    rw [Matrix.of_apply,ho,Matrix.one_apply]
  have h := tracePair_components L e hs T ![k]
  rw [he,inv_one] at h
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    if_true,components_eq_evaluate] at h
  simp only [← covariant_apply] at h ⊢
  have h₁ : e ∘ ![k] = ![e k] := by funext a; fin_cases a; rfl
  have h₂ (i : Fin 2) :
      e ∘ Fin.cons i (Fin.cons i ![k]) = ![e i,e i,e k] := by funext a; fin_cases a <;> rfl
  simpa only [h₁,h₂] using h

include hs ho in
theorem trace_three (T : Tensor W 0 3) (v : W) :
    evaluate Fin.elim0 ![v] (tracePair L T) = ∑ i, evaluate Fin.elim0 ![e i,e i,v] T := by
  let A : Dual ℝ W := (covariantEquiv W 1 (tracePair L T)).toLinearMap ![0] 0
  let B : Dual ℝ W := ∑ i, (covariantEquiv W 3 T).toLinearMap ![e i,e i,0] 2
  have ha (w) : A w = evaluate Fin.elim0 ![w] (tracePair L T) := by
    rw [← covariant_apply]
    have he : Function.update ![(0:W)] 0 w = ![w] := by
      funext a; fin_cases a; simp
    rw [show A w = _ from MultilinearMap.toLinearMap_apply _ _ _ _,he]
  have hb (w) : B w = ∑ i, evaluate Fin.elim0 ![e i,e i,w] T := by
    simp only [B,LinearMap.sum_apply,MultilinearMap.toLinearMap_apply,← covariant_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : Function.update ![e i,e i,0] 2 w = ![e i,e i,w] := by
      funext a; fin_cases a <;> simp [Function.update]
    rw [he]
  have hab : A = B := by
    apply e.ext
    intro i
    rw [ha,hb,trace_three_basis hs ho]
  rw [← ha,← hb,hab]

end Curvature.Initial.LocalLevels
