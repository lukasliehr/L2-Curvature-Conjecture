import Curvature.Einstein.State.Intersection.Embedding
import Curvature.Einstein.State.Metric

/-!
# Continuity of the metric increment in L⁶ ∩ L∞

For `st:a15-wave:iteration`, add the initial discrepancy to the
oriented primitive of the velocity. Compactness of the coefficient
region supplies the initial L∞ bound. This uses the full closed
interval and therefore also applies to every interior subinterval.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Einstein.Iteration.StatePath
open Reduction (E State)

variable {T : ℝ} {K L : Region} {G : Field E} {U : Field State}
    (h : StatePath K L T G U)
include h

theorem initial_sup (c : E) : MemLp (G 0 - fun _ => c) ⊤ volume := by
  obtain ⟨C,hC⟩ := h.initial_bound
  apply memLp_top_of_bound (h.initial.continuous.sub continuous_const).aestronglyMeasurable
    (C + ‖c‖)
  exact .of_forall fun x => (norm_sub_le _ _).trans (add_le_add_left (hC x) _)

theorem intersection_of_constant (c : E) (h₀ : MemLp (G 0 - fun _ => c) 6 volume) :
    IntersectionPath (Icc (-T) T) (fun t x => G t x - c) := by
  have H := ((h.state.linear (Reduction.row 0)).integral h.time).intersection
  apply ((IntersectionPath.constant _ h₀ (h.initial_sup c)).add H).congr
  intro t ht
  change (G 0 - fun _ => c) + primitive (velocity U) t = G t - fun _ => c
  rw [← h.increment ht]
  abel

theorem intersection (h₀ : MemLp (G 0 - fun _ => entryEquiv 4 eta) 6 volume) :
    IntersectionPath (Icc (-T) T) (fun t x => G t x - entryEquiv 4 eta) :=
  h.intersection_of_constant _ h₀

theorem intersection_restrict (h₀ : MemLp (G 0 - fun _ => entryEquiv 4 eta) 6 volume)
    {a : ℝ} (ha : a < T) :
    IntersectionPath (Icc (-a) a) (fun t x => G t x - entryEquiv 4 eta) :=
  (h.intersection h₀).mono (Icc_subset_Icc (neg_le_neg ha.le) ha.le)

end Curvature.Einstein.Iteration.StatePath
