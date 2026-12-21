import Curvature.Graph.TensorJets.Expansion
import Curvature.Graph.TensorJets.Contractions

/-!
# Polynomial structure of the all-covariant curvature jets

Part 6, `st:fd030-4:tensor-jets`. A single finite list of contractions
works for every smooth coordinate metric, including all Lorentzian
metrics. Each positive-order factor is an ordinary metric partial.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Graph.TensorJets
open Chart (IsMetricOn)
open Sobolev (axis)

theorem tensor_jets (j : ℕ) (I : Fin (4+j) → Fin 4) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → Term ℝ (2+j)),
      (∀ i, (T i).orders ≠ [] ∧ ∀ k ∈ (T i).orders, 0 < k ∧ k ≤ j+2) ∧
      (∀ {g U}, IsMetricOn g U → ∀ x ∈ U,
        Chart.curvatureJet g j x (axis ∘ I) = ∑ i, (T i).value g x) := by
  obtain ⟨ι,hι,T,hT⟩ := (component j I).expansion
  refine ⟨ι,hι,T,fun i => ⟨(T i).nonempty (by omega),fun k hk => ?_⟩,hT⟩
  rw [Nat.add_comm j]
  exact (T i).range hk

theorem order_zero (I : Fin 4 → Fin 4) :
    ∃ (ι : Type) (_ : Fintype ι) (T : ι → Term ℝ 2),
      (∀ i, (T i).orders = [2] ∨ (T i).orders = [1,1]) ∧
      (∀ {g U}, IsMetricOn g U → ∀ x ∈ U,
        Chart.curvature g x (axis ∘ I) = ∑ i, (T i).value g x) := by
  obtain ⟨ι,hι,T,_,hT⟩ := tensor_jets 0 I
  exact ⟨ι,hι,T,fun i => (T i).two,hT⟩

end Curvature.Graph.TensorJets
