import Curvature.Harmonic.Transition.Estimates
import Curvature.Harmonic.FixedChart.Limit

/-!
# Ordered jets of the scalar chart differences

For `st:fd019-2:atlas`, smoothness on a neighbourhood of a closed
ball gives L² membership of the classical arrays and identifies them
in all weak identities, including both orders of a mixed derivative.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region size size_nonneg)
open FixedChart (MetricField Strong measure)

variable {U : Set X} {c : X} {r R C : ℝ} {w : ℕ → Scalar} {A : ℕ → MetricField}

namespace Base

private theorem mem_two {E : Type*} [NormedAddCommGroup E] {u : X → E}
    (hu : ContinuousOn u U) (hc : Metric.closedBall c R ⊆ U) : MemLp u 2 (measure c R) :=
  (memLp_two_of_continuousOn (μ := volume) hu hc (isCompact_closedBall _ _)).mono_measure
    (Measure.restrict_mono_set _ ball_subset_closedBall)

theorem ordered {u : Scalar} (ho : IsOpen U) (hc : Metric.closedBall c R ⊆ U)
    (hu : ContDiffOn ℝ ∞ u U) :
    OrderedData (region c R) 2 2 u (D₁ u) (D₂ u) := by
  have h₁ : ContinuousOn (D₁ u) U := fun _ hx =>
    (continuousAt_D₁ (hu.contDiffAt (ho.mem_nhds hx))).continuousWithinAt
  have h₂ : ContinuousOn (D₂ u) U := fun _ hx =>
    (continuousAt_D₂ (hu.contDiffAt (ho.mem_nhds hx))).continuousWithinAt
  have hs : ContDiffOn ℝ ∞ u (region c R) := hu.mono (ball_subset_closedBall.trans hc)
  refine ⟨mem_two hu.continuousOn hc, mem_two h₁ hc, mem_two h₂ hc,
    fun _ => ⟨hs.continuousOn.locallyIntegrableOn isOpen_ball.measurableSet,
      fun i => hasWeakDeriv_of_contDiffOn (hs.of_le (by simp)) (axis i)⟩, ?_⟩
  have ht := hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  intro _ i j
  refine (directional_weak ht (vs := [axis i,axis j]) le_rfl).congr EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (region c R).isOpen.measurableSet] with x hx
  exact H_apply (hs.contDiffAt (isOpen_ball.mem_nhds hx)) (axis i) (axis j)

theorem principal_eq {u : Scalar} (a : MetricField) {x : X} (hu : ContDiffAt ℝ ∞ u x) :
    principal a u x = InteriorHessian.contract (a x) (D₂ u x) := by
  have he (i j : Fin 3) : RicciCoordinates.part i (RicciCoordinates.part j u) x = D₂ u x i j :=
    H_apply hu (axis i) (axis j)
  simp only [principal, InteriorHessian.contract, he, smul_eq_mul]

theorem interior {u : Scalar} {a : MetricField} (hr : 0 < r) (hrR : r < R)
    (hu : ContDiffOn ℝ ∞ u (ball c R)) (ha : ContDiffOn ℝ ∞ a (ball c R))
    (hA : ∀ x ∈ ball c R, ‖a x - 1‖ ≤ 1 / 2)
    (hd : OrderedData (region c R) 2 2 u (D₁ u) (D₂ u)) :
    size (region c r) (D₂ u) ≤ InteriorHessian.constant (R-r) *
      (size (region c R) (principal a u) + (size (region c R) u + size (region c R) (D₁ u))) := by
  have hm (i j) : AEMeasurable (fun x => a x i j) (measure c R) :=
    (RicciCoordinates.coord_regular ha i j).continuousOn.aemeasurable measurableSet_ball
  have h := (InteriorHessian.estimate hr hrR hm
    ((ae_restrict_mem measurableSet_ball).mono hA) hu hd).2
  have h₁ : OrderedData (region c R) 1 2 u (D₁ u) (D₂ u) :=
    ⟨hd.value, hd.first, hd.second, fun _ => hd.gradient (by decide), fun _ => hd.hessian le_rfl⟩
  have he : principal a u =ᵐ[measure c R] fun x => InteriorHessian.contract (a x) (D₂ u x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact principal_eq a (hu.contDiffAt (isOpen_ball.mem_nhds hx))
  rw [Sobolev.Ball.size_sum h₁, if_pos le_rfl, if_neg (by decide : ¬2 ≤ 1), add_zero] at h
  rw [Sobolev.Ball.size_congr (Ω := region c R) (f := principal a u) he]
  exact h

theorem strong_zero {E : Type*} [NormedAddCommGroup E] {v : ℕ → X → E}
    (hm : ∀ n, MemLp (v n) 2 (measure c r))
    (ht : Tendsto (fun n => size (region c r) (v n)) atTop (𝓝 0)) :
    Strong (measure c r) 2 v 0 := by
  refine ⟨hm, MemLp.zero, ?_⟩
  simp only [sub_zero]
  exact (ENNReal.tendsto_toReal_zero_iff fun n => (hm n).2.ne).mp ht

theorem size_zero {E : Type*} [NormedAddCommGroup E] {v : ℕ → X → E}
    (h : Strong (measure c r) 2 v 0) :
    Tendsto (fun n => size (region c r) (v n)) atTop (𝓝 0) := by
  have ht := h.tendsto
  simp only [sub_zero] at ht
  exact (ENNReal.tendsto_toReal_zero_iff fun n => (h.mem n).2.ne).mpr ht

theorem small_two (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (ball c r))
    (h₀ : Strong (measure c r) 2 w 0)
    (h₁ : Strong (measure c r) 2 (fun n => D₁ (w n)) 0)
    (h₂ : Strong (measure c r) 2 (fun n => D₂ (w n)) 0) :
    Small (ball c r) 2 w := by
  intro l hl
  match l with
  | [] => exact h₀
  | [i] => exact ⟨fun n => (h₁.mem n).eval_piLp i, MemLp.zero, tendsto_entry h₁.tendsto i⟩
  | [i,j] =>
    have he (n : ℕ) : (fun x => D₂ (w n) x i j) =ᵐ[measure c r]
        directional [axis i,axis j] (w n) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact (H_apply ((hw n).contDiffAt (isOpen_ball.mem_nhds hx)) (axis i) (axis j)).symm
    refine ⟨fun n => (((h₂.mem n).eval_piLp i).eval_piLp j).ae_eq (he n),MemLp.zero,?_⟩
    exact (tendsto_entry (tendsto_entry h₂.tendsto i) j).congr fun n =>
      eLpNorm_congr_ae ((he n).sub EventuallyEq.rfl)
  | _::_::_::_ => simp at hl

end Base

end Curvature.Harmonic.Transition
