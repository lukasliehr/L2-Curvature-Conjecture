import Curvature.Bel.OpenData

/-!
# Optional terms in finite face sums

For `st:fd021-1:restrictions`, a term involving a restriction is counted
once when supplied and zero times when absent. In particular neither
the sign of the integral nor a nonemptiness assumption is needed.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Restrictions
variable {R : Region} (c : Restrictions R)

@[simp] theorem graph_input : c.graph ∉ c.selected := by simp [mem_selected,graph,top,light]
@[simp] theorem top_selected : c.top ∈ c.selected := Or.inl rfl
@[simp] theorem side_input : c.side ∉ c.selected := by simp [mem_selected,side,top,light]
@[simp] theorem light_selected (o : c.Opt) : c.light o ∈ c.selected := Or.inr ⟨o,rfl⟩
@[simp] theorem bottom_input (s : c.Low) : c.bottom s ∉ c.selected := by
  simp [mem_selected,bottom,top,light]

open scoped Classical in
theorem sum_selected {G : Type*} [AddCommMonoid G] (F : c.Index → G) :
    ∑ i ∈ Finset.univ.filter (· ∈ c.selected), F i =
      F c.top + ∑ o : c.Opt, F (c.light o) := by
  rw [Finset.sum_filter,c.sum_indices]
  simp

open scoped Classical in
theorem sum_inputs {G : Type*} [AddCommMonoid G] (F : c.Index → G) :
    ∑ i ∈ Finset.univ.filter (· ∉ c.selected), F i =
      F c.graph + F c.side + ∑ s : c.Low, F (c.bottom s) := by
  rw [Finset.sum_filter,c.sum_indices]
  simp

end Restrictions
end Curvature.Bel
