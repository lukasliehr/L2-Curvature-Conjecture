import Curvature.Restart.WeightedData.Basic
import Curvature.Analysis.CompactParameter

/-!
# Exhaustion of exterior energies

In the last two steps of `st:fd204-2:weighted-data` pass to the
entire exterior before using finiteness of any tail integral.
On compact shells the real integral gives relative continuity
at both endpoints of any specified time set.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.Exterior.Continuity

def outer (L : ℝ) (W : X → ℝ) :=
  ∫⁻ x in (exterior L : Set X), ENNReal.ofReal (W x)

def shell (r R : ℝ) := {x : X | ‖x‖ ∈ Icc r R}

theorem shell_compact (r R : ℝ) : IsCompact (shell r R) :=
  (isCompact_closedBall (0:X) R).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun _ hx => mem_closedBall_zero_iff.mpr hx.2

theorem outer_mono {a b : ℝ} (hab : a ≤ b) (W : X → ℝ) :
    outer b W ≤ outer a W :=
  lintegral_mono_set (fun _ hx => hab.trans_lt hx)

theorem exhaust {a : ℝ} {D : ℝ≥0∞} {W : X → ℝ}
    (h : ∀ P : ℕ, a < P →
      (∫⁻ x in (exterior a : Set X) ∩ Metric.ball 0 (P:ℝ), ENNReal.ofReal (W x)) ≤ D) :
    outer a W ≤ D := by
  obtain ⟨N,hN⟩ := exists_nat_gt a
  let V (n : ℕ) := (exterior a : Set X) ∩ Metric.ball 0 ((N+n:ℕ):ℝ)
  have he : (exterior a : Set X) = ⋃ n, V n := by
    ext x
    rw [mem_iUnion]
    refine ⟨fun hx => ?_,fun ⟨_,hx⟩ => hx.1⟩
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n,hx,mem_ball_zero_iff.mpr
      (hn.trans_le (Nat.cast_le.mpr (Nat.le_add_left _ _)))⟩
  have hd : Monotone V := fun i j hij =>
    inter_subset_inter_right _ (Metric.ball_subset_ball
      (Nat.cast_le.mpr (Nat.add_le_add_left hij N)))
  rw [outer,he,setLIntegral_iUnion_of_directed _ hd.directed_le]
  exact iSup_le fun n => h _ (hN.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _)))

theorem outer_zero {a : ℝ} {W : X → ℝ} (hc : ContinuousOn W (exterior a))
    (hf : outer a W < ⊤) : Tendsto (fun L => outer L W) atTop (𝓝 0) := by
  let F (L : ℝ) := (exterior L : Set X).indicator (fun x => ENNReal.ofReal (W x))
  have hm := (hc.aestronglyMeasurable (μ := volume) (exterior a).isOpen.measurableSet).aemeasurable.ennreal_ofReal
  have ht := tendsto_lintegral_filter_of_dominated_convergence' (μ := vol (exterior a))
    (l := atTop) (F := F) (f := fun _ => 0) (fun x => ENNReal.ofReal (W x))
    (.of_forall fun L => hm.indicator (exterior L).isOpen.measurableSet)
    (.of_forall fun _ => .of_forall fun _ => indicator_le_self' (fun _ _ => zero_le) _)
    hf.ne (.of_forall fun x => EventuallyEq.tendsto ((eventually_ge_atTop ‖x‖).mono
      fun L hL => indicator_of_notMem (show x ∉ (exterior L : Set X) from not_lt.mpr hL) _))
  rw [lintegral_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop a] with L hL
  dsimp only [F]
  rw [lintegral_indicator (exterior L).isOpen.measurableSet,
    Measure.restrict_restrict_of_subset (show (exterior L : Set X) ⊆ exterior a
      from fun _ hx => hL.trans_lt hx)]
  rfl

theorem shell_limit {J : Set ℝ} {s : ℝ} (hs : s ∈ J) {d : ℝ → X → ℝ}
    {a b : ℝ} (hc : ContinuousOn (Function.uncurry d) (J ×ˢ shell a b))
    (hn : ∀ t ∈ J, ∀ x ∈ shell a b, 0 ≤ d t x)
    (hz : ∀ x ∈ shell a b, d s x = 0) :
    Tendsto (fun t => ∫⁻ x in shell a b, ENNReal.ofReal (d t x)) (𝓝[J] s) (𝓝 0) := by
  have hk := shell_compact a b
  have hi := continuousOn_setIntegral_compact (μ := volume) hk hc
  have he : (∫ x in shell a b, d s x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hz
  have ht := ENNReal.tendsto_ofReal (hi s hs)
  simp only [he,ENNReal.ofReal_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ofReal_integral_eq_lintegral_ofReal (integrableOn_compact_section hk hc ht)
    ((ae_restrict_mem hk.measurableSet).mono fun _ hx => hn t ht _ hx)

end Curvature.Restart.Exterior.Continuity
