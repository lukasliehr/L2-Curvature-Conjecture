import Curvature.Geometry.MetricTransport

/-!
# Pullback of arbitrary mixed tensor fields

For `st:fm208-1:isometric-pullbacks`, a linear equivalence pulls
upper factors back by its inverse and covectors by its dual. These
operations apply to every rank and preserve every mixed contraction.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Topology Manifold
noncomputable section

namespace Curvature.IsometricPullback

section Algebra
open Tensor

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {r s : ℕ} (L : V ≃ₗ[ℝ] W)

def fibre (r s : ℕ) : Tensor W r s ≃ₗ[ℝ] Tensor V r s :=
  TensorProduct.congr (PiTensorProduct.congr (fun _ : Fin r => L.symm))
    (PiTensorProduct.congr (fun _ : Fin s => L.dualMap))

theorem fibre_elementary (v : Fin r → W) (w : Fin s → Dual ℝ W) :
    fibre L r s (elementary v w) = elementary (L.symm ∘ v) (L.dualMap ∘ w) := by
  simp only [fibre,elementary,TensorProduct.congr_tmul,PiTensorProduct.congr_tprod]
  rfl

theorem evaluate_fibre [FiniteDimensional ℝ W] (A : Tensor W r s)
    (u : Fin r → Dual ℝ V) (v : Fin s → V) :
    evaluate u v (fibre L r s A) = evaluate (L.symm.dualMap ∘ u) (L ∘ v) A := by
  rw [expansion (finBasis ℝ W) A]
  simp only [map_sum,map_smul,fibre_elementary,evaluate_elementary,
    Function.comp_apply,LinearEquiv.dualMap_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dual_basis (b : Basis ι ℝ V) (j : ι) :
    L.symm.dualMap (b.dualBasis j) = (b.map L).dualBasis j := by
  apply (b.map L).ext
  intro i
  rw [LinearEquiv.dualMap_apply,Module.Basis.dualBasis_apply_self,
    Module.Basis.map_apply,LinearEquiv.symm_apply_apply,Module.Basis.dualBasis_apply_self]

theorem components_fibre [FiniteDimensional ℝ W] (b : Basis ι ℝ V) (A : Tensor W r s) :
    components b r s (fibre L r s A) = components (b.map L) r s A := by
  funext ij
  rw [components_eq_evaluate,components_eq_evaluate,evaluate_fibre]
  simp only [Function.comp_def,dual_basis,Module.Basis.map_apply]

end Algebra

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
local notation "I" => 𝓘(ℝ,E)
variable (e : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M N ∞) {r s : ℕ}

def tangent (p : M) : TangentSpace I p ≃ₗ[ℝ] TangentSpace I (e p : N) :=
  (e.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv

theorem tangent_apply (p : M) (u : TangentSpace I p) :
    tangent e p u = mfderiv I I e p u := rfl

def pull (A : Tensor.Field E N r s) : Tensor.Field E M r s :=
  fun p => fibre (tangent e p) r s (A (e p))

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem evaluate (A : Tensor.Field E N r s) (p : M)
    (u : Fin r → Dual ℝ (TangentSpace I p)) (v : Fin s → TangentSpace I p) :
    Tensor.evaluate u v (pull e A p) = Tensor.evaluate
      ((tangent e p).symm.dualMap ∘ u) (tangent e p ∘ v) (A (e p)) := by
  letI : FiniteDimensional ℝ (TangentSpace I (e p)) := inferInstanceAs (FiniteDimensional ℝ E)
  exact evaluate_fibre (tangent e p) (A (e p)) u v

theorem components (A : Tensor.Field E N r s) (p : M) (b : Basis ι ℝ (TangentSpace I p)) :
    Tensor.components b r s (pull e A p) = Tensor.components (b.map (tangent e p)) r s (A (e p)) := by
  letI : FiniteDimensional ℝ (TangentSpace I (e p)) := inferInstanceAs (FiniteDimensional ℝ E)
  exact components_fibre (tangent e p) b (A (e p))

theorem contract (A : Tensor.Field E N (r+1) (s+1)) (i : Fin (r+1)) (j : Fin (s+1)) :
    pull e (fun x => Tensor.contract i j (A x)) = fun x => Tensor.contract i j (pull e A x) := by
  funext x
  letI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := finBasis ℝ (TangentSpace I x)
  apply (Tensor.components b r s).injective
  funext ij
  rw [components, Tensor.contract_components,Tensor.contract_components,components]

theorem product {q t : ℕ} (A : Tensor.Field E N r s) (B : Tensor.Field E N q t) :
    pull e (fun x => Tensor.product (A x) (B x)) = fun x => Tensor.product (pull e A x) (pull e B x) := by
  funext x
  letI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  let b := finBasis ℝ (TangentSpace I x)
  apply (Tensor.components b (r+q) (s+t)).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  obtain ⟨⟨a,c⟩,rfl⟩ := (Fin.appendEquiv r q).surjective i
  obtain ⟨⟨d,f⟩,rfl⟩ := (Fin.appendEquiv s t).surjective j
  rw [components]
  change Tensor.components (b.map (tangent e x)) _ _ _ (Fin.append a c,Fin.append d f) =
    Tensor.components b _ _ _ (Fin.append a c,Fin.append d f)
  rw [Tensor.product_components,Tensor.product_components,components,components]

end Curvature.IsometricPullback
