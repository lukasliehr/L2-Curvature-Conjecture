import Curvature.Einstein.State.Iteration
import Curvature.Einstein.State.Limit.Convergence
import Curvature.Einstein.State.Limit.Equation

/-!
# Strong convergence and recovery of all time derivatives

Lemma 27.37. The contraction is in the multi-index norm at zero.
After passage to the limit at every spatial order, evaluation of the
equation at a fixed point and the primitive identity give the time
bootstrap in each of the same spaces.

See `st:fd029-3:iteration-limit`.
-/

open Filter MeasureTheory Set Module
open scoped BoundedContinuousFunction ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration

open Sobolev (axis MultiIndex Hs L2Class)

open Reduction (E State decode)

variable {Λ I₂ : ℝ} {hΛ : 1 ≤ Λ} {p : Parameters hΛ I₂}
    {G₀ : Domain → E} {U₀ : Domain → State}
variable {T : ℝ} {K L : Region} {G : Field E} {U : Field State}

/-- The fixed physical class determines every higher lift, including
the derivatives coming from the primitive equation. -/
theorem StatePath.upgrade (h : StatePath K L T G U) (he : Solves T G U U) :
    SmoothPath K L T G U := by
  have H (k : ℕ) : Curve (Icc (-T) T) k U := by
    induction k with
    | zero => exact h.state
    | succ k ih =>
      rw [Nat.cast_succ]
      exact ih.increase (h.rhs_curve ih ih) he h.time
  refine ⟨h,h.state.continuous,fun m => ⟨h.state.atOrder m,?_,fun _ ht => h.state.represents m ht⟩⟩
  apply contDiffOn_infty.mpr
  intro k
  have hk : ContDiffOn ℝ k ((H k).atOrder m) (Icc (-T) T) := by
    simpa using (H k).regular m
  exact hk.congr fun _ ht => h.state.atOrder_eq (H k) m ht

structure Solution (p : Parameters hΛ I₂) (G₀ : Domain → E) (U₀ : Domain → State)
    (G : Field E) (U : Field State) : Prop where
  smooth : SmoothPath (canonical hΛ) (Filled.outer hΛ) p.T G U
  initial : G 0 = G₀
  state : U 0 = U₀
  values : ∀ t ∈ Icc (-p.T) p.T, ∀ x, decode (G t x) ∈ Filled.K Λ
  equation : Solves p.T G U U
  bound : pathSize (Icc (-p.T) p.T) 2 U ≤ p.H
  high : ∀ m : ℕ, 2 ≤ m → pathSize (Icc (-p.T) p.T) m U ≤ p.high m * size m U₀

theorem Initial.limit (d : Initial hΛ I₂ G₀ U₀) (p : Parameters hΛ I₂) :
    ∃ (G : Field E) (U : Field State), Solution p G₀ U₀ G U ∧
      ∀ m, Tendsto (fun n => pathSize (Icc (-p.T) p.T) m ((d.sequence p n).U - U)) atTop (𝓝 0) := by
  let f := d.sequence p
  let v := fun n => (f n).U
  have hn := fun n => (f n).path
  have hi := fun n => (f n).initial
  have hu : ∀ n, Curve (Icc (-p.T) p.T) ⊤ (v n) := fun n => (hn n).smooth
  obtain ⟨U,hU,hc⟩ := curve_limit_of_higher p.positive hu (d.converges_geometrically p)
    (fun m hm => ⟨_,d.high p m hm⟩)
  have hinit : U 0 = U₀ := by
    refine limit_value hu hU (hc 0) p.zero_mem ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    exact (d.solve n).1
  have he := Limit.solves hn hi hU hc (fun n => (d.solve n).2)
  have hg := Limit.statePath hn hi hU hc
  refine ⟨evolveMetric G₀ U,U,
    ⟨hg.upgrade he,evolveMetric_initial _ _,hinit,?_,he,
      limit_bound hu hU (hc 2) isCompact_Icc p.nonempty (d.low_size p),
      fun m hm => limit_bound hu hU (hc m) isCompact_Icc p.nonempty (d.high p m hm)⟩,
    fun m => pathSize_sub_tendsto hu hU (hc m) p.nonempty⟩
  exact fun _ ht => Limit.metric_closed hn hi hU hc (Filled.K_closed Λ) (fun n => (f n).range) ht

end Curvature.Einstein.Iteration
