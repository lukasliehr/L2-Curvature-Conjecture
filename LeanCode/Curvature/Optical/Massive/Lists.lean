import Curvature.Optical.Massive.Lists.Fourier
import Curvature.Optical.Massive.Lists.Restricted
import Curvature.Optical.Massive.Lists.FixedTests

/-!
# Real component norms and restrictions

Lemma `st:ff110-1:lists`. The finite ambient list is the direct sum
of the full real tensor types after splitting any complex summands.
`Projection.graph_closure` identifies the graph of the subbundle
with the closed graph on constrained compact smooth tests.
`Split.size`, `Split.domain` and `Split.project_split` treat the
independent Fourier splitting of arbitrary complex Euclidean lists.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Massive
open Sharp.Frame (Leaf)
open scoped Sharp.Frame.Leaf
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 180000

variable {ι : Type*} [Fintype ι] {K : ℝ} {p q : ι → ℕ} {L : Leaf K}

private theorem closure_full {V Z : Type*} [TopologicalSpace V] (f : Z → V)
    (h : ∀ u, ∃ z : ℕ → Z, Tendsto (fun n => f (z n)) atTop (𝓝 u)) :
    closure (Set.range f) = univ := by
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨z,hz⟩ := h u
  exact mem_closure_of_tendsto hz (.of_forall fun n => mem_range_self (z n))

omit [Fintype ι] in
theorem Graph.full_closure (L : Leaf K) (p q : ι → ℕ) :
    closure (Set.range (Graph.lift (p := p) (q := q) L)) = univ :=
  closure_full (Graph.lift L) (Graph.approximate L)

private theorem add_squares {a b : ℝ} {d e f : ι → ℝ}
    (ha : a = ∑ i, d i) (hb : b = ∑ i, e i) (h : ∀ i, d i = e i + f i) :
    a = b + ∑ i, f i := by
  rw [ha,hb,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h i

namespace Projection
variable (R : Projection L p q)

theorem graph_norm (u : R.Domain) :
    ‖u‖ ^ 2 = ‖R.iota u‖ ^ 2 + ∑ i, ‖L.gradient₁ (p i + q i) (u.val i)‖ ^ 2 := by
  have hh (i : ι) : ‖u.val i‖ ^ 2 =
      ‖Sums.part i (R.iota u).val‖ ^ 2 + ‖L.gradient₁ (p i + q i) (u.val i)‖ ^ 2 :=
    (L.graph_norm (u.val i)).trans
      (congrArg (fun x => ‖x‖ ^ 2 + ‖L.gradient₁ (p i + q i) (u.val i)‖ ^ 2)
        (Graph.inclusion_part L u.val i).symm)
  exact add_squares (f := fun i => ‖L.gradient₁ (p i + q i) (u.val i)‖ ^ 2)
    (R.graph_sq u) (R.pivot_sq (R.iota u)) hh

theorem lists (x : R.Pivot) :
    (x ∈ Set.range R.iota ↔ ∀ i, Sums.part i x.val ∈ Set.range (L.include₁ (p i + q i))) ∧
    ‖x‖^2 = ∑ i, ‖Sums.part i x.val‖^2 ∧
    (∀ u : R.Domain, ‖u‖^2 = ∑ i, ‖u.val i‖^2) ∧
    (∀ v, ‖R.restrictPivot v‖ ≤ ‖v‖) ∧ (∀ w, ‖R.restrictGraph w‖ ≤ ‖w‖) ∧
    ∀ w, R.iota (R.restrictGraph w) = R.restrictPivot (Graph.inclusion L p q w) :=
  ⟨R.membership x,R.pivot_sq x,R.graph_sq,R.restrictPivot_bound,R.restrictGraph_bound,
    R.iota_restrict⟩

end Projection
end Curvature.Optical.Massive
