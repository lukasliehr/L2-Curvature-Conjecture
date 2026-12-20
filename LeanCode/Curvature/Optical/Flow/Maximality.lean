import Curvature.Optical.Flow.Slices
import Curvature.Optical.Flow.Smooth

/-!
# Maximality and uniqueness of the flow

Lemma 29.16, `st:optical:maximal-flow`. Equality of total curve
representatives is required only on the common maximal interval.
-/

open Filter Set Curvature.Parabolic
open scoped Topology ContDiff

namespace Curvature.Optical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every solution through the same point is a restriction, even on an
interval with one or both endpoints included. -/
structure MaximalSolution (U : Set (ℝ × E)) (V : ℝ × E → E) (s : ℝ) (a : E)
    (I : Set ℝ) (z : ℝ → E) : Prop where
  solution : Solution U V I z
  initial : s ∈ I ∧ z s = a
  extendsAll : ∀ {J w}, Solution U V J w → s ∈ J → w s = a → J ⊆ I ∧ EqOn z w J

variable {U : Set (ℝ × E)} {V : ℝ × E → E} {s : ℝ} {a : E}

theorem MaximalSolution.unique {I J : Set ℝ} {z w : ℝ → E}
    (h : MaximalSolution U V s a I z) (h' : MaximalSolution U V s a J w) :
    I = J ∧ EqOn z w I := by
  obtain ⟨h₁, heq⟩ := h'.extendsAll h.solution h.initial.1 h.initial.2
  exact ⟨Subset.antisymm h₁ (h.extendsAll h'.solution h'.initial.1 h'.initial.2).1, heq.symm⟩

variable [FiniteDimensional ℝ E]

theorem maximal_solution {k : ℕ∞} (hU : IsOpen U) (hv : SpatialRegular k U V) (hk : 1 ≤ k)
    (ha : (s, a) ∈ U) :
    IsOpen (flowTime U V s a) ∧ ContDiffOn ℝ 1 (trajectory U V s a) (flowTime U V s a) ∧
    MaximalSolution U V s a (flowTime U V s a) (trajectory U V s a) := by
  refine ⟨isOpen_flowTime hU hv hk s a, flow_time_C1 hU hv hk ha,
    flow_solution hU hv hk ha, flow_initial hU hv hk ha, ?_⟩
  intro J w hw hs he
  exact ⟨hw.subset_flowTime hs he, fun _ ht => hw.flow_eq hU hv hk hs he ht⟩

theorem smooth_flow (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ V U) :
    ContDiffOn ℝ ∞ (flow U V) (flowDomain U V) := by
  simpa using contDiffOn_flow hU (spatialRegular_of_smooth hU hv) le_top (ℓ := ⊤) hv

end Curvature.Optical
