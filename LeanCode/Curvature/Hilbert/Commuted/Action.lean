import Curvature.Hilbert.Commuted.Slot
import Curvature.Hilbert.Commuted.Extraction
import Curvature.Hilbert.Commuted.Field
import Curvature.Hilbert.CovariantProducts.Lift
import Curvature.DivCurl.Recovery.Commute.Exchange

/-!
# The covariant commutator as a finite list

Each old lower slot, including any previous derivative slots,
has the negative curvature action. The case of rank zero is
the empty sum. The two orientations of the four-tensor agree
by the curvature pair symmetry in the mixed entry formula.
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
open DivCurl (Frame frame_nonempty)
open DivCurl.Recovery.Commute (mixed_entry inv_frame entry)

theorem action_components (T : Field X M 0 s) (e : Frame hg p) (v : Fin s)
    (i j : Spatial) (J : Fin s → Spatial) :
    components e.val 0 _ ((action v).field hg (hg.jetTensor 0) T p)
        (Fin.elim0,Fin.cons i (Fin.cons j J)) =
      ∑ k, e.val.dualBasis k (hg.mixed p (e.val i) (e.val j) (e.val (J v))) *
        components e.val 0 s (T p) (Fin.elim0,Function.update J v k) := by
  have he : Matrix.of (fun i j => hg.flat p (e.val i) (e.val j)) = 1 := by
    ext i j
    rw [Matrix.of_apply,Matrix.one_apply]
    exact e.property _ _
  have hx (k : Spatial) := mixed_entry hg ⟨p,e.val⟩ i j k (J v)
  simp only [inv_frame hg e,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    entry] at hx
  rw [action,Op.field,Op.eval,tracePair_components _ e.val (hg.symm p),he,inv_one]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Op.eval,permute_components,Equiv.symm_symm,actionOrder_labels,Op.tensor_components,hx]

theorem K_action {T : Field X M 0 s} (hT : Rg T univ) :
    K hg T = -(∑ v : Fin s, (action v).field hg (hg.jetTensor 0) T) := by
  funext p
  obtain ⟨e⟩ := frame_nonempty hg (by simp [X]) p
  apply (components e.val _ _).injective
  funext ⟨a,L⟩
  rw [Subsingleton.elim a Fin.elim0]
  obtain ⟨⟨i,U⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (s+2) => Spatial)).surjective L
  obtain ⟨⟨j,J⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (s+1) => Spatial)).surjective U
  have hh := covariant_commutation_lower hg.toSmoothMetric isOpen_univ (mem_univ p) hT
    e.val (e.val i) (e.val j) J
  rw [insert_basis,insert_basis,insert_basis,insert_basis] at hh
  have hcons : (Fin.consEquiv (fun _ : Fin (s+2) => Spatial))
      (i,(Fin.consEquiv (fun _ : Fin (s+1) => Spatial)) (j,J)) =
      Fin.cons i (Fin.cons j J) := rfl
  rw [hcons]
  simp only [K_components hg,Pi.neg_apply,Finset.sum_apply,map_neg,
    map_sum,action_components hg T e]
  exact hh

end Curvature.Hilbert.Commuted
