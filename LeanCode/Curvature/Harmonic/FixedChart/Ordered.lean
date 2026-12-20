import Curvature.Harmonic.FixedChart.Basic

/-!
# Smooth fields on interior balls of a fixed chart

For `sc:harmonic:strong-fixed-chart`, smoothness on the open chart
alone ensures finiteness of the individual L² sizes on smaller balls.
The coordinate Ricci equation uses the same two ordered slots.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region)
open RicciCoordinates (Comparable Metric₂ gauge hess ricci Q harmonic_ricci)

variable {c x : Point} {r ρ Λ : ℝ} {u : MetricField}

private theorem mem_two {E : Type*} [NormedAddCommGroup E] {v : Point → E}
    (hv : ContinuousOn v (ball c ρ)) (hr : r < ρ) : MemLp v 2 (measure c r) :=
  (memLp_two_of_continuousOn (μ := volume) hv (closedBall_subset_ball hr)
    (isCompact_closedBall _ _)).mono_measure (Measure.restrict_mono_set _ ball_subset_closedBall)

/-- The ordered Hessian is a representative of every second partial in
the weak formulation. -/
theorem weak_hessian (hs : ContDiffOn ℝ ∞ u (ball c ρ)) :
    Elliptic.WeakHessian (region c ρ) u (D₂ u) := by
  have ht : ContDiffOn ℝ (↑(2:ℕ) : ℕ∞ω) u (region c ρ) :=
    hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  intro i j
  refine (directional_weak ht (vs := [axis i,axis j]) le_rfl).congr EventuallyEq.rfl ?_
  filter_upwards [ae_restrict_mem (region c ρ).isOpen.measurableSet] with x hx
  exact H_apply (hs.contDiffAt (isOpen_ball.mem_nhds hx)) (axis i) (axis j)

theorem ordered_of_smooth (hs : ContDiffOn ℝ ∞ u (ball c ρ)) (hr : r < ρ) :
    OrderedData (region c r) 2 2 u (D₁ u) (D₂ u) := by
  have h₁ : ContinuousOn (D₁ u) (ball c ρ) := fun _ hx =>
    (continuousAt_D₁ (hs.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have h₂ : ContinuousOn (D₂ u) (ball c ρ) := fun _ hx =>
    (continuousAt_D₂ (hs.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have h : ContDiffOn ℝ ∞ u (region c r) := hs.mono (ball_subset_ball hr.le)
  exact ⟨mem_two hs.continuousOn hr, mem_two h₁ hr, mem_two h₂ hr,
    fun _ => ⟨h.continuousOn.locallyIntegrableOn isOpen_ball.measurableSet,
      fun i => hasWeakDeriv_of_contDiffOn (h.of_le (by simp)) (axis i)⟩,
    fun _ => weak_hessian h⟩

private theorem regular_two (hs : ContDiffOn ℝ ∞ u (ball c ρ)) :
    ContDiffOn ℝ 2 u (ball c ρ) := by
  simpa using hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)

theorem ricci_mem (h : Comparable (region c ρ) Λ u) (hs : ContDiffOn ℝ ∞ u (ball c ρ))
    (hr : r < ρ) : MemLp (ricci u) 2 (measure c r) := by
  have hh : Metric₂ u (region c ρ) := ⟨isOpen_ball,regular_two hs,h.symmetric,
    fun y hy => (h.positive y hy).det_pos.ne'⟩
  apply mem_two _ hr
  rw [continuousOn_iff_continuous_restrict]
  exact continuous_matrix fun i j => (Metric₂.ricci_continuous (Ω := region c ρ) hh i j).restrict

theorem ordered_equation (h : Comparable (region c ρ) Λ u) (hs : ContDiffOn ℝ ∞ u (ball c ρ))
    (hg : ∀ x ∈ ball c ρ, ∀ j, gauge u j x = 0) (hx : x ∈ ball c ρ) :
    InteriorHessian.contract (u x)⁻¹ (D₂ u x) =
      (-2:ℝ) • ricci u x + (2:ℝ) • Q (u x)⁻¹ (fun i => D₁ u x i) := by
  have he (a b : Fin 3) : D₂ u x a b = hess u x a b :=
    (H_apply (hs.contDiffAt (isOpen_ball.mem_nhds hx)) (axis a) (axis b)).symm
  rw [InteriorHessian.contract_principal]
  ext i j
  simp only [Matrix.of_apply, RicciCoordinates.principal, he]
  exact harmonic_ricci isOpen_ball (regular_two hs) h.positive hg hx i j

end Curvature.Harmonic.FixedChart
