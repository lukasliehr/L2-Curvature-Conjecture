import Curvature.ScalarRegion.ConnectionProducts.Scalar

/-!
# The product rule for the slot action

Lemma 124.8 (`st:fm187-1:connection-products`). Differentiate
the two finite sums in the actual frame. Scalar germs suffice, so
the action is available on relatively open subsets of a capped slab.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ScalarRegion.ConnectionProducts
open Tensor Chart Cap
open Connection (Setting Mat sign D)

variable {r s : ℕ}

def actionLeft (W : Entries Slot r s) : Mat →ₗ[ℝ] Entries Slot r s where
  toFun U := curvatureAction U W
  map_add' U V := by
    simp only [curvatureAction,infinitesimal_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' c U := by
    simp only [curvatureAction,infinitesimal,powerDifferential_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_sub,RingHom.id_apply]

def actionRight (U : Mat) : Entries Slot r s →ₗ[ℝ] Entries Slot r s where
  toFun W := curvatureAction U W
  map_add' W V := by
    simp only [curvatureAction,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' c W := by
    simp only [curvatureAction,Matrix.smul_mul,Matrix.mul_smul,smul_sub,RingHom.id_apply]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {p : M} {X : ∀ q : M, TangentSpace I q}

local notation "S" => 𝓘(ℝ,ℝ)

private theorem pair_deriv {ι : Type*} [Fintype ι] {U V : ι → M → ℝ}
    (hu : ∀ i, MDifferentiableAt I S (U i) p) (hv : ∀ i, MDifferentiableAt I S (V i) p)
    (u : TangentSpace I p) :
    MDifferentiableAt I S (fun q => ∑ i, U i q * V i q) p ∧
    mvfderiv I (fun q => ∑ i, U i q * V i q) p u =
      (∑ i, mvfderiv I (U i) p u * V i p) + ∑ i, U i p * mvfderiv I (V i) p u := by
  have h := Current.derivative_sum (f := fun i q => U i q * V i q)
    (fun i => (hu i).mul (hv i)) u
  refine ⟨h.1,h.2.trans ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mvfderiv_fun_mul (hu i) (hv i),add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    ring

private theorem slot_deriv {α : Type*} [Fintype α] {U V : α → Slot → M → ℝ}
    (hu : ∀ i j, MDifferentiableAt I S (U i j) p)
    (hv : ∀ i j, MDifferentiableAt I S (V i j) p) (u : TangentSpace I p) :
    MDifferentiableAt I S (fun q => ∑ i, ∑ j, U i j q * V i j q) p ∧
    mvfderiv I (fun q => ∑ i, ∑ j, U i j q * V i j q) p u =
      (∑ i, ∑ j, mvfderiv I (U i j) p u * V i j p) +
      ∑ i, ∑ j, U i j p * mvfderiv I (V i j) p u := by
  have h := Current.derivative_sum (f := fun i q => ∑ j, U i j q * V i j q)
    (fun i => (pair_deriv (hu i) (hv i) u).1) u
  refine ⟨h.1,h.2.trans ?_⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (pair_deriv (hu i) (hv i) u).2

theorem action_deriv {U : M → Mat} {W : M → Entries Slot r s}
    (hu : ∀ i j, MDifferentiableAt I S (fun q => U q i j) p)
    (hw : ∀ i j, MDifferentiableAt I S (fun q => W q i j) p)
    (u : TangentSpace I p) (i : Fin r → Slot) (j : Fin s → Slot) :
    MDifferentiableAt I S (fun q => curvatureAction (U q) (W q) i j) p ∧
    mvfderiv I (fun q => curvatureAction (U q) (W q) i j) p u =
      curvatureAction (Matrix.of fun k l => mvfderiv I (fun q => U q k l) p u) (W p) i j +
      curvatureAction (U p) (Matrix.of fun k l => mvfderiv I (fun q => W q k l) p u) i j := by
  have ha := slot_deriv (fun a l => hu (i a) l)
    (fun a l => hw (Function.update i a l) j) u
  have hb := slot_deriv (fun a l => hu l (j a))
    (fun a l => hw i (Function.update j a l)) u
  simp only [curvatureAction_apply,Matrix.of_apply]
  refine ⟨ha.1.sub hb.1,?_⟩
  rw [mvfderiv_fun_sub ha.1 hb.1,sub_apply,ha.2,hb.2]
  ring

end Curvature.ScalarRegion.ConnectionProducts
