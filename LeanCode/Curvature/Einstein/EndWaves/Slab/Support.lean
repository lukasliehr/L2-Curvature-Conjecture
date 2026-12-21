import Curvature.Einstein.EndWaves.Slab.Initial
import Curvature.Measure.TestConvolution

/-!
# Compact support of the initial state for each fixed radius

For step 3 of `st:fe001-1:waves`, the support radius can grow.
The all-orders membership and sixth-power assumption on a given
truncation need no estimate independent of its radius.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.EndWaves.Slab

open ConstraintFields (Field Patch)
open CanonicalSlab (initial initialMetric initialVelocity)
open Extension.Ball.Density (D₁)

variable {s R : ℝ} {p : ℕ} {g l : Field} {a b : ℝ → Field}
    (h : Truncated s p g l a b) (hR : s+3+20 < R)

include h hR

theorem decay : CanonicalSlab.Decay (a R) := by
  have hc : Continuous (a R - fun _ => 1) :=
    (contDiffOn_univ.mp (h.patch R hR).smooth_metric).continuous.sub continuous_const
  have hk : HasCompactSupport (a R - fun _ => 1) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpatialVector) (2*R))
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h' => hx (sub_eq_zero.mpr (h.flat R hR x h'.le).1)
  exact hc.memLp_of_hasCompactSupport hk

theorem raw_zero {x : SpatialVector} (hx : 2*R < ‖x‖) : raw (a R) (b R) x = 0 := by
  have he : a R =ᶠ[𝓝 x] fun _ => 1 :=
    ((Weighted.exterior (2*R)).isOpen.eventually_mem hx).mono fun y hy =>
      (h.flat R hR y (le_of_lt hy)).1
  have hd : fderiv ℝ (a R) x = 0 := by
    rw [he.fderiv_eq]
    simp
  apply Reduction.state_ext
  intro i
  rw [map_zero]
  cases i using Fin.cases with
  | zero =>
    rw [raw,Iteration.initialState_time,Function.comp_apply,(h.flat R hR x hx.le).2,map_zero]
  | succ i =>
    have H := congrFun (raw_space (h.patch R hR) i) x
    change Reduction.row i.succ (raw (a R) (b R) x) = pad (fderiv ℝ (a R) x (Sobolev.axis i)) at H
    rw [H,hd,zero_apply,map_zero]

theorem state_compact : HasCompactSupport (initial (a R) (b R)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpatialVector) (2*R))
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  apply le_of_not_gt
  intro h'
  apply hx
  have hz := raw_zero h hR h'
  apply Reduction.state_ext
  intro i
  rw [map_zero]
  cases i using Fin.cases with
  | zero =>
    simp only [initial,Iteration.initialState_time,velocity_initial (h.patch R hR),hz,map_zero]
  | succ i =>
    rw [initial,Iteration.initialState_space,← Iteration.initialState_space _
      (pad ∘ b R),show Iteration.initialState (initialMetric (a R)) (pad ∘ b R) x =
        raw (a R) (b R) x from rfl,hz,map_zero]

theorem all_orders : Iteration.AllOrders (initial (a R) (b R)) := by
  intro q
  have hs := state_smooth (h.patch R hR)
  refine memSobolev_of_jets
    ((hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl q)).contDiffOn) fun α => ?_
  rw [Weighted.vol_top]
  exact (Sobolev.directional_contDiff hs _).continuous.memLp_of_hasCompactSupport
    (Sobolev.compact_directional hs (state_compact h hR) _)

end Curvature.Einstein.EndWaves.Slab
