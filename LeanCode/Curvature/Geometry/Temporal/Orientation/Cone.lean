import Curvature.Measure.Coarea.Temporal.Basic
import Curvature.Geometry.ClockTransport

/-!
# The clock cone at a point

In `st:classical-assembly:setting`, the clock kernel is spacelike.
Two timelike vectors on which the clock increases have a negative
pairing, as seen by forming a linear combination in this kernel.
-/

open Filter Set Manifold
open scoped Manifold Topology ContDiff
noncomputable section

namespace Curvature.Coarea.TemporalSlab

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [IsManifold I ∞ M] {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : TemporalSlab (V := V) I g J t P j)
    {p : M} {S v : TangentSpace I p}

include h

theorem kernel_nonneg (hv : mvfderiv I t p v = 0) : 0 ≤ g p v v := by
  by_cases h0 : v = 0
  · rw [h0,map_zero]
  · exact (h.spatial_positive hv h0).le

theorem dt_ne_of_timelike (hv : Timelike g v) : mvfderiv I t p v ≠ 0 :=
  fun hc => (not_lt.mpr (h.kernel_nonneg hc)) hv

theorem timelike_pair_neg (hs : Timelike g S) (hs' : 0 < mvfderiv I t p S)
    (hv : Timelike g v) (hv' : 0 < mvfderiv I t p v) : g p v S < 0 := by
  let a := mvfderiv I t p v
  let b := mvfderiv I t p S
  let Q := b • v - a • S
  have hQ : mvfderiv I t p Q = 0 := by
    unfold Q
    rw [map_sub, map_smul, map_smul,smul_eq_mul,smul_eq_mul]
    exact sub_eq_zero.mpr (mul_comm b a)
  have hqq := h.kernel_nonneg hQ
  by_contra! hvs
  have hvQ : g p v Q < 0 := by
    change g p v (b • v - a • S) < 0
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg hs' hv).trans_le (mul_nonneg hv'.le hvs))
  have hsQ : 0 < g p S Q := by
    change 0 < g p S (b • v - a • S)
    rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h.metric.symm p S v]
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg hv' hs).trans_le (mul_nonneg hs'.le hvs))
  apply hqq.not_gt
  change g p (b • v - a • S) Q < 0
  rw [map_sub (g p),map_smul (g p),map_smul (g p),sub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact sub_neg.mpr ((mul_neg_of_pos_of_neg hs' hvQ).trans (mul_pos hv' hsQ))

theorem timelike_pair_iff (hs : Timelike g S) (hs' : 0 < mvfderiv I t p S)
    (hv : Timelike g v) : g p v S < 0 ↔ 0 < mvfderiv I t p v := by
  refine ⟨fun hvs => ?_,h.timelike_pair_neg hs hs' hv⟩
  rcases (h.dt_ne_of_timelike hv).lt_or_gt with hn|hn
  · have hn' : Timelike g (-v) := by
      rw [Timelike,map_neg (g p),neg_apply,map_neg,neg_neg]
      exact hv
    have hc := h.timelike_pair_neg hs hs' hn' (by rwa [map_neg,neg_pos])
    rw [map_neg,neg_apply,neg_lt_zero] at hc
    exact (hc.not_ge hvs.le).elim
  · exact hn

theorem clock_cone_iff_dt_pos (v : TangentSpace I p) :
    g p (-gradient I g t p) v < 0 ↔ 0 < mvfderiv I t p v := by
  rw [map_neg,neg_apply,h.metric.toSmoothMetric.gradient_pairing,neg_lt_zero]

theorem clock_cone_iff_reference (hs : Timelike g S) (hs' : 0 < mvfderiv I t p S)
    (v : TangentSpace I p) :
    (Timelike g v ∧ g p (-gradient I g t p) v < 0) ↔
      Timelike g v ∧ g p v S < 0 := by
  rw [h.clock_cone_iff_dt_pos]
  exact and_congr_right fun hv => (h.timelike_pair_iff hs hs' hv).symm

end Curvature.Coarea.TemporalSlab
