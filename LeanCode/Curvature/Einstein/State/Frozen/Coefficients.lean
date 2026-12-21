import Curvature.Einstein.State.Frozen.Basic
import Curvature.Einstein.State.Metric
import Curvature.Einstein.State.Slab

/-!
# Bounded systems for the two-sided linear step

For `st:fd029-3:linear-step`, reverse the spatial matrices for the
backward solve. Use the same lower and upper constants on every
shifted subinterval, including the full translated interval.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.SmoothPath

open Reduction (E State decode)
open Wave (Point centeredSlab)
open Wave.Centered (shift_time negative_time)

variable {T R : ℝ} {K L : Region} {G : Field E} {V : Field State} (h : SmoothPath K L T G V)

include h

theorem shift (hR : 0 < R) (hRT : R ≤ 2*T) :
    ((system G).shift T).Bounded R L.timeLower L.timeUpper := by
  obtain ⟨h₀,hA,_⟩ := (h.toStatePath.boundedJets h.smooth).reduced h.values
  have ht := h₀.shift h.time hR hRT
  have hs (j) := (hA j).shift h.time hR hRT
  refine ⟨hR,L.timeLower_pos,L.timeLower_le_timeUpper,ht.1,fun j => (hs j).1,
    contDiffOn_const,ht.2,fun j => (hs j).2,?_,fun p _ => Reduction.A₀_symm _,
    fun j p _ => Reduction.A_symm _ j,fun p hp => ?_⟩
  · exact Wave.bounded_of_constant (r := 0) hR contDiffOn_const ⟨0,fun _ _ _ => rfl⟩
  · exact Reduction.bounds (h.values _ (shift_time (Icc_subset_Icc_right hRT hp)) p.2)

theorem backward : (system G).backward.Bounded T L.timeLower L.timeUpper := by
  obtain ⟨h₀,hA,_⟩ := (h.toStatePath.boundedJets h.smooth).reduced h.values
  have ht := h₀.backward h.time
  have hs (j) := (hA j).backward_neg h.time
  refine ⟨h.time,L.timeLower_pos,L.timeLower_le_timeUpper,ht.1,fun j => (hs j).1,
    (contDiffOn_const (c := (0 : Reduction.Op))).neg,ht.2,fun j => (hs j).2,?_,
    fun p _ => Reduction.A₀_symm _,fun j p _ => ?_,fun p hp => ?_⟩
  · exact Wave.bounded_of_constant (r := 0) h.time (contDiffOn_const (c := (0 : Reduction.Op))).neg
      ⟨-0,fun _ _ _ => rfl⟩
  · apply LinearMap.IsSymmetric.isSelfAdjoint
    intro u v
    change inner ℝ (-(Reduction.A (G (-p.1) p.2) j u)) v =
      inner ℝ u (-(Reduction.A (G (-p.1) p.2) j v))
    rw [inner_neg_left,inner_neg_right]
    exact congrArg Neg.neg ((Reduction.A_symm (G (-p.1) p.2) j).isSymmetric u v)
  · exact Reduction.bounds (h.values _ (negative_time hp) p.2)

theorem shift_full : ((system G).shift T).Bounded (2*T) L.timeLower L.timeUpper :=
  h.shift (by linarith [h.time]) le_rfl

theorem shift_short : ((system G).shift T).Bounded T L.timeLower L.timeUpper :=
  h.shift h.time (by linarith [h.time])

theorem force_bounded : BoundedJets (Icc (-T) T) ⊤ (force G V) := by
  obtain ⟨h₀,_,_,hB⟩ := (h.toStatePath.boundedJets h.smooth).reduced h.values
  have hv := h.smooth.boundedJets
  exact h₀.clm_apply ((hB.clm_apply hv).clm_apply hv)

end Curvature.Einstein.Iteration.SmoothPath
