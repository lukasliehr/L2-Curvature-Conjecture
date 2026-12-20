import Curvature.Harmonic.Transition.Base
import Curvature.Harmonic.Transition.Forcing
import Curvature.Harmonic.Transition.Gain
import Curvature.Harmonic.Transition.Mixed
import Curvature.Harmonic.LimitCutoffs.Local

/-!
# Interior regularity of transition differences

`st:fd019-2:atlas`, Steps 2 and 3. The starting field may fail to be
smooth on a finite prefix. A single reindexing at the start of the
proof suffices on the entire overlap. The balls and cutoff estimates
can then be chosen separately at each point.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open FixedChart (MetricField)

variable {U O : Set X} {A : ℕ → MetricField} {B : MetricField} {C : ℝ} {f : ℕ → Scalar} {u : Scalar}

private theorem local_mixed (ha : InverseConvergence U A B)
    (hb : ∀ n, ∀ x ∈ U, ‖A n x - 1‖ ≤ 1/2)
    (hu : ContDiffOn ℝ ∞ u U) (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U)
    (ht : TendstoUniformlyOn (fun n => f n - u) 0 atTop U)
    (hd : ∀ n, ∀ x ∈ U, ‖fderiv ℝ (f n - u) x‖ ≤ C)
    (he : ∀ n, EqOn (principal (A n) (f n - u)) (principal (B - A n) u) U)
    (x : X) (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ Mixed V f u := by
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ha.isOpen.mem_nhds hx)
  let r := R/4
  have hr : 0 < r := by unfold r; positivity
  have h₂ : r < 2*r := by linarith
  have h₃ : 2*r < 3*r := by linarith
  have h₄ : 3*r < R := by unfold r; linarith
  have hc : closure (ball x R) ⊆ U := closure_ball_subset_closedBall.trans hsub
  have hk := (isCompact_closedBall x R).of_isClosed_subset isClosed_closure
    (closure_ball_subset_closedBall (x := x) (ε := R))
  have hF := (ha.forcing hu hk hc).congr isOpen_ball fun n =>
    (he n).symm.mono (ball_subset_closedBall.trans hsub)
  have hw (n) : ContDiffOn ℝ ∞ (f n - u) U := (hf n).sub hu
  have hbase := base ha.isOpen (by linarith : 0 < 3*r) h₄ hsub hw ha.smooth hb ht hd hF
  have hc₃ := (closedBall_subset_closedBall (x := x) h₄.le).trans hsub
  have hF₃ := hF.mono (ball_subset_ball h₄.le)
  obtain ⟨hs₃,ht₁⟩ := gain_one (by linarith : 0 < 2*r) h₃ hc₃ ha hb hw hbase hF₃
  obtain ⟨hs₄,ht₂⟩ := gain_two hr h₂ ((closedBall_subset_closedBall h₃.le).trans hc₃)
    ha hb hw hs₃ (hF₃.mono (ball_subset_ball h₃.le))
  have hU := (ball_subset_ball (x := x) (h₂.trans (h₃.trans h₄)).le).trans
    (ball_subset_closedBall.trans hsub)
  exact ⟨ball x r,isOpen_ball,mem_ball_self hr,
    mixed_of_small isOpen_ball (fun n => (hf n).mono hU) (hu.mono hU) (ht.mono hU)
      (fun i => (ht₁ i).mono (ball_subset_ball h₂.le)) ht₂ hs₄⟩

/-- Scalar transition theorem with all hypotheses imposed on the overlap,
and with convergence on any relatively compact inner open set. -/
theorem scalar_mixed (ha : InverseConvergence U A B)
    (hb : ∀ n, ∀ x ∈ U, ‖A n x - 1‖ ≤ 1/2) (hu : ContDiffOn ℝ ∞ u U)
    (ht : TendstoUniformlyOn (fun n => f n - u) 0 atTop U)
    (hd : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n - u) U ∧
      (∀ x ∈ U, ‖fderiv ℝ (f n - u) x‖ ≤ C) ∧
      EqOn (principal (A n) (f n - u)) (principal (B - A n) u) U)
    (hk : IsCompact (closure O)) (hs : closure O ⊆ U) : Mixed O f u := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hd
  let i := fun n => N+n
  have hi : StrictMono i := fun _ _ h => Nat.add_lt_add_left h _
  have hn (n) := hN (i n) (Nat.le_add_right _ _)
  have hf (n) : ContDiffOn ℝ ∞ (f (i n)) U := by
    simpa only [Pi.sub_apply, sub_add_cancel] using ((hn n).1.add hu : ContDiffOn ℝ ∞ ((f (i n) - u) + u) U)
  refine Mixed.of_add N (Mixed.of_local hk fun x hx => ?_)
  exact local_mixed (f := f ∘ i) (ha.subseq hi) (fun n => hb (i n)) hu hf
    (ht.seq_tendstoUniformlyOn i hi.tendsto_atTop)
    (fun n => (hn n).2.1) (fun n => (hn n).2.2) x (hs hx)

end Curvature.Harmonic.Transition
