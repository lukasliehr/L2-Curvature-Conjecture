import Curvature.Einstein.State.Wave.Reduction
import Curvature.Einstein.Ricci
import Curvature.Einstein.State.Stationary

/-!
# The geometric reduced equation of a smooth fixed point

For `st:a15-wave:iteration` the same metric realizes the prescribed
initial data, stays in the coefficient region, has Lorentz signature,
and solves both the componentwise and geometric reduced equations on
the open slab.
-/

open Filter MeasureTheory Set Module
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Iteration.SmoothPath
open Sobolev (axis)
open Reduction (E State decode toJet)

variable {T : ℝ} {K L : Region} {G : Field E} {U : Field State} {p : Einstein.X}
    (h : SmoothPath K L T G U)
include h

theorem metric_data {G₀ v₀ : Domain → E} (hg : G 0 = G₀) (hu : U 0 = initialState G₀ v₀) :
    Einstein.HasData (openSlab T) (metricField G) (decode ∘ G₀) (decode ∘ v₀) := by
  have he := h.metric_initial
  rw [hg,hu] at he
  simp only [initialState_time] at he
  exact he

theorem metric_isMetricOn : Chart.IsMetricOn (Einstein.metric (metricField G)) (openSlab T) :=
  Einstein.isMetricOn (isOpen_openSlab T) h.metric_smooth h.metric_regular

theorem metric_wave (he : Solves T G U U) (hp : p ∈ openSlab T) (i j : Fin 4) :
    Einstein.wave (metricField G) p i j =
      (reducedSource (metricField G p) (Einstein.jet (metricField G) p)).val i j := by
  let eval : Sym 4 →ₗ[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).comp
    (selfAdjoint.submodule ℝ (Mat 4)).subtype
  have H := congrArg eval (h.metric_contraction he hp)
  simp only [map_sum,map_smul,smul_eq_mul] at H
  exact H

theorem metric_solves (he : Solves T G U U) :
    Einstein.Solves (openSlab T) reducedSource (metricField G) :=
  ⟨h.metric_smooth,h.metric_regular,(equation_open (isOpen_openSlab T) _).mpr
    fun _ hp => h.metric_wave he hp⟩

theorem reduced (he : Solves T G U U) (hp : p ∈ openSlab T) :
    reducedAt (metricField G) p :=
  (reducedAt_iff (isOpen_openSlab T) h.metric_smooth h.metric_regular hp).mpr (h.metric_wave he hp)

theorem geometric_reduced (he : Solves T G U U) (hp : p ∈ openSlab T) (v w : Einstein.X) :
    let g := metricField G
    Chart.ricci (Einstein.metric g) p v w =
      (1/2:ℝ) * (Chart.oneFormD (Einstein.metric g) (covector g) p v w +
        Chart.oneFormD (Einstein.metric g) (covector g) p w v) :=
  (reduced_iff (isOpen_openSlab T) h.metric_smooth h.metric_regular hp).mp (h.reduced he hp) v w

end Curvature.Einstein.Iteration.SmoothPath
