import Curvature.Extension.Classical.Boundary.Assembly.Fields
import Curvature.Extension.Classical.Boundary.Weak.Source
import Curvature.Extension.Classical.Residual.Trace

/-!
# Pointwise agreement and constraints for the selected smooth fields

For `repair:classical-extension:theorem` (1), continuity upgrades the
equalities of classes on the corresponding open sets. Every Cartesian
derivative extends the resulting ball equality to its closed boundary.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Extension.Classical.Boundary

open Weighted

private theorem from_matrix {u v : X → Sym} {μ : Measure X}
    (he : matrixField u =ᵐ[μ] matrixField v) : u =ᵐ[μ] v := by
  filter_upwards [he] with x hx using Subtype.ext (entries.injective hx)

private theorem eq_ball {u v : X → Sym} {D : Region} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiffOn ℝ ∞ v D) (hD : closedBall (0 : X) 1 ⊆ (D : Set X))
    (he : u =ᵐ[volume.restrict Radial.innerBall] v) :
    EqOn u v (closedBall 0 1) ∧ ∀ m : ℕ,
      EqOn (iteratedFDeriv ℝ m u) (iteratedFDeriv ℝ m v) (closedBall 0 1) := by
  have hh : EqOn u v (Metric.ball 0 1) :=
    Measure.eqOn_open_of_ae_eq he isOpen_ball hu.continuous.continuousOn
      (hv.continuousOn.mono (ball_subset_closedBall.trans hD))
  have hc : closedBall (0 : X) 1 ⊆ closure (Metric.ball 0 1) := by
    rw [closure_ball _ one_ne_zero]
  refine ⟨hh.of_subset_closure hu.continuous.continuousOn (hv.continuousOn.mono hD)
    ball_subset_closedBall hc, fun m => ?_⟩
  have he' : EqOn (iteratedFDeriv ℝ m u) (iteratedFDeriv ℝ m v) (Metric.ball 0 1) := by
    intro x hx
    have h : u =ᶠ[𝓝 x] v := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hh hy
    exact (h.iteratedFDeriv ℝ m).eq_of_nhds
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  exact he'.of_subset_closure (hu.continuous_iteratedFDeriv hm).continuousOn
    (fun _ hx => ((hv.contDiffAt (D.isOpen.mem_nhds (hD hx))).continuousAt_iteratedFDeriv
      hm).continuousWithinAt) ball_subset_closedBall hc

namespace Fields

variable {c : Choices} {d : Data} {s : Low.Param → Correction} (w : Fields c d s)

theorem agree_g : EqOn w.g d.g (closedBall 0 1) ∧ ∀ m : ℕ,
    EqOn (iteratedFDeriv ℝ m w.g) (iteratedFDeriv ℝ m d.g) (closedBall 0 1) :=
  eq_ball w.g_smooth d.g_smooth d.contains (d.agreement c w.exterior).1

theorem agree_k : EqOn w.k d.k (closedBall 0 1) ∧ ∀ m : ℕ,
    EqOn (iteratedFDeriv ℝ m w.k) (iteratedFDeriv ℝ m d.k) (closedBall 0 1) :=
  eq_ball w.k_smooth d.k_smooth d.contains (from_matrix
    (EventuallyEq.trans (ae_restrict_of_ae w.k_ae) (d.agreement c w.exterior).2))

theorem positive : Positive (matrixField w.g) univ := w.elliptic.positive

theorem trace_zero (x : X) : metricTrace (matrixField w.g) (matrixField w.k) x = 0 := by
  have hg := Interior.matrix_smooth w.g_smooth
  have hk := Interior.matrix_smooth w.k_smooth
  have hi := inverse_smooth (Ω := ⊤) hg.contDiffOn w.positive
  have h : ContDiffOn ℝ ∞ (metricTrace (matrixField w.g) (matrixField w.k)) univ :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (coord_smooth hi i j).mul (coord_smooth (Ω := ⊤) hk.contDiffOn i j)
  have he : metricTrace (matrixField w.g) (matrixField w.k) =ᵐ[volume] 0 := by
    filter_upwards [w.k_ae] with y hy
    unfold metricTrace
    simp only [hy]
    exact Residual.metricTrace_joinedK w.in_ball y
  exact congrFun (Measure.eq_of_ae_eq he (continuousOn_univ.mp h.continuousOn) continuous_zero) x

theorem equations (x : X) :
    scalarCurvature Radial.partial₁ (matrixField w.g) x = normKsq (matrixField w.g) (matrixField w.k) x ∧
    divergence Radial.partial₁ (matrixField w.g) (matrixField w.k) x = 0 := by
  have hg := Interior.matrix_smooth w.g_smooth
  have hk := Interior.matrix_smooth w.k_smooth
  have hc := constraint_smooth (Ω := ⊤) hg.contDiffOn hk.contDiffOn w.positive
  have he := PhiRaw_agrees (Ω := ⊤) (g := matrixField w.g) w.weak_data EventuallyEq.rfl
    (Residual.on_top w.k_ae.symm) hg.contDiffOn hk.contDiffOn w.positive
  have hs := Measure.eq_of_ae_eq ((Residual.on_volume he).symm.trans w.constraints)
    (continuousOn_univ.mp hc.continuousOn) continuous_zero
  have hx := congrFun hs x
  exact ⟨sub_eq_zero.mp (congrArg WithLp.fst hx), congrArg WithLp.snd hx⟩

end Fields
end Curvature.Extension.Classical.Boundary
