import Curvature.WaveAtlas.Transition.Basic

/-!
# Transport of a single harmonic clock

For `st:a15-collar:transition` and `st:fd203-3:local`, the target
time is a nonzero constant multiple of the source time. This covers
both reflection and a time-preserving change of spatial coordinates.
Only the time row of the connection is traced.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.WaveAtlas.Transition

open Einstein
open Sobolev (axis Domain)
open Registration
open Registration.Gauge (cap cone Clock Field)
local notation "Ω" => Einstein.NormalFlow.slab


open Gauge (connectionRow connectionRow_apply)

variable {O V : Set X} {g h : Field} {x : X} {H : X → X} {c : ℝ}

theorem clock_trace (ho : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hu : MapsTo g O regular) (hx : x ∈ O) :
    Chart.metricTrace (metric g) (connectionRow g 0) x = -scalarWave g (coordinate 0) x := by
  rw [wave_coordinate,neg_neg,(isMetricOn ho hg hu).metricTrace_eq_sum hx
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,gram_metric]
  have hb (i : Fin 4) : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i = axis i :=
    RicciCoordinates.basis_apply i
  simp only [hb,connectionRow_apply,christoffel_eq ho hg hu hx]

theorem connection_time (P : Chart.MetricPullbackOn H (metric g) (metric h) O O V)
    (he : ∀ x ∈ O, H x 0 = c * x 0) (hx : x ∈ O) (i j : Fin 4) :
    connectionRow h 0 (H x) (fderiv ℝ H x (axis i)) (fderiv ℝ H x (axis j)) =
      c * connectionRow g 0 x (axis i) (axis j) := by
  have hd {y : X} (hy : y ∈ O) := clock_derivative P.source.isOpen P.smooth he hy
  have hf : (fun y => fderiv ℝ (fun z => H z 0) y (axis j)) =ᶠ[𝓝 x]
      fun _ => c * (axis j : X) 0 := by
    filter_upwards [P.source.isOpen.eventually_mem hx] with y hy
    rw [Gauge.project_deriv ((P.contDiffAt hy).differentiableAt (by simp)),hd hy]
  have hz : fderiv ℝ (fderiv ℝ H) x (axis i) (axis j) 0 = 0 := by
    rw [← Gauge.second_component P.source.isOpen P.smooth hx,hf.fderiv_eq,fderiv_const_apply]
    rfl
  have hm := hd hx (Chart.christoffel (metric g) x (axis i) (axis j))
  rw [P.christoffel_map hx,PiLp.add_apply,hz,zero_add] at hm
  exact hm

theorem clock_pullback (P : Chart.MetricPullbackOn H (metric g) (metric h) O O V)
    (hg : ContDiffOn ℝ ∞ g O) (hgu : MapsTo g O regular)
    (hh : ContDiffOn ℝ ∞ h V) (hhu : MapsTo h V regular)
    (hc : c ≠ 0) (he : ∀ x ∈ O, H x 0 = c * x 0) (ht : Clock V h) :
    Clock O g := by
  intro x hx
  let L := fderiv ℝ H x
  let D := LinearEquiv.ofBijective L.toLinearMap ⟨P.injective hx,P.surjective hx⟩
  let B := (RicciCoordinates.basis 4).map D
  have hb (i) : B i = fderiv ℝ H x (axis i) := by
    rw [show B = _ from rfl,Basis.map_apply,RicciCoordinates.basis_apply]
    rfl
  have hm : Chart.gram (metric h (H x)) B = (g x).val := by
    ext i j
    rw [Chart.gram_apply,hb,hb,← P.metric _ hx,metric_axis]
  have h₁ := clock_trace P.target.isOpen hh hhu (P.mapsTo hx)
  rw [ht _ (P.mapsTo hx),neg_zero,P.target.metricTrace_eq_sum (P.mapsTo hx) B,hm] at h₁
  apply neg_eq_zero.mp
  rw [← clock_trace P.source.isOpen hg hgu hx,P.source.metricTrace_eq_sum hx
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,gram_metric]
  apply (mul_eq_zero.mp (show c * _ = 0 from ?_)).resolve_left hc
  have hb' (i : Fin 4) : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i = axis i :=
    RicciCoordinates.basis_apply i
  simp only [Finset.mul_sum,hb']
  simp only [hb,connection_time P he hx] at h₁
  exact Eq.trans (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) h₁

end Curvature.WaveAtlas.Transition
