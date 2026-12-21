import Curvature.Einstein.State.Metric
import Curvature.Einstein.EuclideanNorms
import Curvature.Sobolev.Homogeneous

/-!
# Metric differences controlled by spatial rows

For `st:fd029-3:iteration-bounds`, subtract the two increments from
the common initial metric. This gives membership at each integer order
without an L² assumption on either metric. The spatial rows of the two
states give the actual weak gradient of their metric difference.
-/

open Filter MeasureTheory Set TopologicalSpace Module
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Einstein.Iteration

open Reduction (E State)
open Sobolev (axis Gradient S₃ HasWeakDeriv)
open Weighted (MemSobolev unweightedNorm)

variable {T t : ℝ} {K L : Region} {G G' : Field E} {V V' : Field State}
    (h : StatePath K L T G V) (h' : StatePath K L T G' V')

local notation "I" => Icc (-T) T

/-- Only the three spatial rows. -/
def spatialRows (u : State) : Gradient 3 E :=
  WithLp.toLp 2 fun j => Reduction.row j.succ u

theorem spatialRows_le (u : State) : ‖spatialRows u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Sobolev.gradient_norm_sq,Reduction.norm_sq,Fin.sum_univ_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

include h h'

theorem metric_difference_mem (hi : G 0 = G' 0) (m : ℕ) (ht : t ∈ I) :
    MemSobolev ⊤ m (G t - G' t) := by
  have hf : MemSobolev ⊤ m (G t - G 0) := by
    rw [h.increment ht]
    exact ((h.state.linear (Reduction.row 0)).integral h.time).memSobolev m ht
  have hg : MemSobolev ⊤ m (G' t - G' 0) := by
    rw [h'.increment ht]
    exact ((h'.state.linear (Reduction.row 0)).integral h'.time).memSobolev m ht
  rw [hi] at hf
  simpa only [sub_sub_sub_cancel_right] using hf.sub hg

theorem metric_difference_gradient (ht : t ∈ I) (j : Fin 3) :
    HasWeakDeriv volume ⊤ [axis j] (G t - G' t)
      (fun x => spatialRows ((V t - V' t) x) j) := by
  have he : (fun x => spatialRows ((V t - V' t) x) j) =
      fun x => fderiv ℝ (G t - G' t) x (axis j) := by
    funext x
    rw [fderiv_sub (h.gradient t ht x).1 (h'.gradient t ht x).1,sub_apply,
      (h.gradient t ht x).2 j,(h'.gradient t ht x).2 j]
    change Reduction.row j.succ (V t x - V' t x) = _
    rw [map_sub]
  rw [he]
  have hc : ContDiffOn ℝ 1 (G t - G' t) (⊤ : Weighted.Region) :=
    (((h.smooth_space ht).sub (h'.smooth_space ht)).of_le (by simp)).contDiffOn
  exact Sobolev.hasWeakDeriv_of_contDiffOn hc (axis j)

theorem metric_difference_six (hi : G 0 = G' 0) (ht : t ∈ I) :
    MemLp (G t - G' t) 6 volume ∧
      eLpNorm (G t - G' t) 6 volume ≤ ENNReal.ofReal S₃ * eLpNorm (V t - V' t) 2 volume := by
  let D := fun x => spatialRows ((V t - V' t) x)
  have hg : MemLp (G t - G' t) 2 volume := by
    rw [← Weighted.vol_top]
    exact (metric_difference_mem h h' hi 1 ht).memLp_two
  have hv : MemLp (V t - V' t) 2 volume := by
    rw [← Weighted.vol_top]
    exact (h.state.memSobolev 0 ht).memLp_two.sub (h'.state.memSobolev 0 ht).memLp_two
  have hd (j : Fin 3) : MemLp (fun x => D x j) 2 volume :=
    hv.continuousLinearMap_comp (Reduction.row j.succ)
  obtain ⟨hm,hb,_⟩ := Sobolev.Homogeneous.h1_l6 ℝ (G := D) hg
    (metric_difference_gradient h h' ht) hd
  exact ⟨hm,hb.trans (mul_le_mul_right (eLpNorm_mono fun _ => spatialRows_le _) _)⟩

end Curvature.Einstein.Iteration
