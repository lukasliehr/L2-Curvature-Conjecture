import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Mean value bound on a closed segment

For `st:xb-014:segment-mean-value`, continuity of the derivative on
the open domain gives an attained finite supremum on the segment.
This includes the case of coincident endpoints.
-/

open Filter Set
open scoped ContDiff Topology

namespace Curvature.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : E → F} {x y : E} {U : Set E}

theorem compact_segment (x y : E) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem segment_mean_value (ho : IsOpen U) (hs : segment ℝ x y ⊆ U)
    (hv : ContDiffOn ℝ 1 v U) :
    let A := (fun z => ‖fderiv ℝ v z‖) '' segment ℝ x y
    BddAbove A ∧ sSup A ∈ A ∧ ‖v y - v x‖ ≤ ‖y-x‖ * sSup A := by
  intro A
  have hc : IsCompact A := (compact_segment x y).image_of_continuousOn
    ((hv.continuousOn_fderiv_of_isOpen ho le_rfl).norm.mono hs)
  have hn : A.Nonempty := (show (segment ℝ x y).Nonempty from ⟨x,left_mem_segment ℝ x y⟩).image _
  refine ⟨hc.bddAbove,hc.sSup_mem hn,?_⟩
  rw [mul_comm]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hv.contDiffAt (ho.mem_nhds (hs hz))).differentiableAt one_ne_zero)
    (fun _ hz => le_csSup hc.bddAbove (mem_image_of_mem _ hz))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-- The zero extension and the original function have the same derivative
at every point of the open domain. -/
theorem segment_zero_extension (ho : IsOpen U) (hv : ContDiffOn ℝ 1 v U) :
    ContDiffOn ℝ 1 (U.indicator v) U ∧ EqOn (fderiv ℝ (U.indicator v)) (fderiv ℝ v) U := by
  refine ⟨hv.congr fun _ hx => indicator_of_mem hx v,fun x hx => ?_⟩
  have he : U.indicator v =ᶠ[𝓝 x] v := (ho.eventually_mem hx).mono fun _ hy => indicator_of_mem hy v
  exact he.fderiv_eq

end Curvature.Calculus
