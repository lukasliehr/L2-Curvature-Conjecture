import Curvature.Hilbert.Commuted.Action
import Curvature.Hilbert.Commuted.Term

/-!
# One commutation of the rough Laplacian

The two pieces of the differentiated inner action and the full
outer action give three lists. The first is empty in rank zero,
as required by the scalar case of Lemma 6.26.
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
variable {m : ℕ}

def innerLeft (v : Fin m) : Term (m+1) :=
  .mk 1 m (by have := v.isLt; omega) (by omega) (.trace (action v).left)

def innerRight (v : Fin m) : Term (m+1) :=
  .mk 0 (m+1) (by omega) (by omega) (.trace (action v).right)

def outer (v : Fin (m+1)) : Term (m+1) :=
  .mk 0 (m+1) (by omega) (by omega) (.trace (.perm (action v) (swapNext m)))

def extra (m : ℕ) : List (Term (m+1)) :=
  List.ofFn innerLeft ++ List.ofFn innerRight ++ List.ofFn outer

theorem derivative_action {T : Field X M 0 m} (hT : Rg T univ) :
    D (K hg T) =
      -(∑ v : Fin m, ((action v).left.field hg (hg.jetTensor 1) T +
        (action v).right.field hg (hg.jetTensor 0) (D T))) := by
  let f (v : Fin m) := (action v).field hg (hg.jetTensor 0) T
  have hf (v : Fin m) : Rg (f v) univ :=
    (action v).regular hg (curvature_regular hg 0) hT
  have hh := sum_regular f hf (List.ofFn id)
  have he := derivative_sum hg f hf (List.ofFn id)
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,id_eq] at hh he
  rw [K_action hg hT,derivative_neg hg hh,he]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun v _ => ?_)
  rw [curvature_succ hg 0]
  exact (action v).derivative hg (curvature_regular hg 0) hT

set_option maxRecDepth 3500 in
theorem step_extra {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w) (m : ℕ) :
    rough hg (jet hg w (m+1)) - D (rough hg (jet hg w m)) = -total hg w (extra m) := by
  have h := jet_regular hg hw m
  rw [jet_succ,step hg h,derivative_action hg h,
    K_action hg (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ h),extra,
    total_append,total_append]
  simp only [total,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Finset.sum_add_distrib]
  funext p
  let L : Tensor (TangentSpace I p) 0 (m+3) →ₗ[ℝ] Tensor (TangentSpace I p) 0 (m+1) :=
    traceLinear (hg.flat p)
  let R : Tensor (TangentSpace I p) 0 (m+3) →ₗ[ℝ] Tensor (TangentSpace I p) 0 (m+3) :=
    permLinear (swapNext m)
  simp only [Pi.add_apply,Pi.neg_apply,Finset.sum_apply,trace,reindex]
  simp only [show @tracePair (TangentSpace I p) _ _ (hg.flat p) (m+1) = L from rfl,
    show @permute _ _ _ _ _ _ (swapNext m).symm = R from rfl,
    map_neg,map_add,map_sum]
  rw [← neg_add]
  simp only [innerLeft,innerRight,outer,Term.value,Op.field,Op.eval,jet_succ]
  rfl

end Curvature.Hilbert.Commuted
