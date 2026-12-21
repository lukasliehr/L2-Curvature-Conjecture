import Curvature.Hilbert.Commuted.Group
import Curvature.Hilbert.Commuted.Norm

/-!
# Bilinear evaluation and bounds of finite lists

Every term comes with the same integer coefficient −1, from
the sign of the curvature action on a lower slot. Multiplicity
in the list records the integer multiplicity in the formula.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hilbert.Commuted
open Tensor Tensor.WeightedContractions
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} (hg : IsRiemannian I g)
    {r s t u : ℕ} {p : M}
local notation "b" => Initial.basis
local notation "Rg" => Tensor.RegularOn b ∞
local notation "D" => Tensor.covariantDerivative b hg.toSmoothMetric

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] tangent
open DivCurl (frame_nonempty)

def cost (l : List (Op r s t)) : ℝ := (l.map Op.cost).sum

theorem cost_nonneg (l : List (Op r s t)) : 0 ≤ cost l :=
  List.sum_nonneg fun _ ha => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    exact a.cost_nonneg

section BilinearSum
variable {U V W ι : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : ι → U →ₗ[ℝ] V →ₗ[ℝ] W)

private def signedSum (l : List ι) : U →ₗ[ℝ] V →ₗ[ℝ] W := -(l.map f).sum

private theorem signed_nil (P : U) (Q : V) : signedSum f [] P Q = 0 := by
  simp [signedSum]

private theorem signed_cons (a : ι) (l : List ι) (P : U) (Q : V) :
    signedSum f (a::l) P Q = -f a P Q + signedSum f l P Q := by
  simp only [signedSum,List.map_cons,List.sum_cons,neg_add,LinearMap.add_apply,LinearMap.neg_apply]

end BilinearSum

def evaluate (p : M) (l : List (Op r s t)) :
    Tensor (TangentSpace I p) 0 r →ₗ[ℝ] Tensor (TangentSpace I p) 0 s →ₗ[ℝ]
      Tensor (TangentSpace I p) 0 t :=
  signedSum (fun op => (op.linear (hg.flat p)).choose) l

theorem evaluate_nil (P : Tensor (TangentSpace I p) 0 r) (Q : Tensor (TangentSpace I p) 0 s) :
    evaluate hg p ([] : List (Op r s t)) P Q = 0 := by
  exact signed_nil (fun op : Op r s t => (op.linear (hg.flat p)).choose) P Q

theorem evaluate_cons (a : Op r s t) (l : List (Op r s t))
    (P : Tensor (TangentSpace I p) 0 r) (Q : Tensor (TangentSpace I p) 0 s) :
    evaluate hg p (a::l) P Q = -a.eval (hg.flat p) P Q + evaluate hg p l P Q := by
  have h := signed_cons (fun op : Op r s t => (op.linear (hg.flat p)).choose) a l P Q
  rw [(a.linear (hg.flat p)).choose_spec] at h
  exact h

theorem evaluate_fields (l : List (Op r s t)) (P : Field X M 0 r) (Q : Field X M 0 s) (p : M) :
    evaluate hg p l (P p) (Q p) = -fields hg l P Q p := by
  induction l with
  | nil => rw [evaluate_nil]; simp [fields]
  | cons a l ih =>
    rw [evaluate_cons,ih]
    simp only [fields,List.map_cons,List.sum_cons,Pi.add_apply,neg_add,Op.field]

theorem evaluate_bound (l : List (Op r s t)) (P : Tensor (TangentSpace I p) 0 r)
    (Q : Tensor (TangentSpace I p) 0 s) :
    hg.tensorNorm (evaluate hg p l P Q) ≤ cost l * (hg.tensorNorm P * hg.tensorNorm Q) := by
  induction l with
  | nil =>
    obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
    rw [evaluate_nil,norm_array hg e]
    simp [lowerArray,DivCurl.arrayNorm,cost]
  | cons a l ih =>
    rw [evaluate_cons,show cost (a::l) = a.cost + cost l from by simp [cost],add_mul]
    refine (norm_add hg _ _).trans (add_le_add ?_ ih)
    rw [norm_neg hg]
    exact a.bound hg P Q

theorem norm_sum {ι : Type*} [Fintype ι] (f : ι → Tensor (TangentSpace I p) 0 t) :
    hg.tensorNorm (∑ i, f i) ≤ ∑ i, hg.tensorNorm (f i) := by
  classical
  induction Finset.univ (α := ι) using Finset.induction_on with
  | empty =>
    obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
    rw [Finset.sum_empty,Finset.sum_empty,norm_array hg e]
    simp [lowerArray,DivCurl.arrayNorm]
  | @insert i z hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (norm_add hg _ _).trans (add_le_add le_rfl ih)

end Curvature.Hilbert.Commuted
