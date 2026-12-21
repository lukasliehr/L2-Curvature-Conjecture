import Curvature.Introduction.Development.Slabs.Basic
import Curvature.Registration.Reversal

/-!
# A physical slab on a positive initial time interval

For `st:fd217-1:registration`, use the actual closed cut with the
original normal labels. Its label metric is the complete initial
metric, independently of the size of the time interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Development

open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)
open Registration (Physical)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) (hd : d.Smooth)
    {b : ℝ} (hb : 0 < b) (hbJ : Icc 0 b ⊆ J.carrier)

theorem physical_prefix :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hbJ
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
    Physical R (C.metric g) K (restricted t K) (d.product.restrict (K := K) hbJ) 0 b D.g := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
  exact ⟨rfl,C.temporalSpace d.space hbJ,
    fun _ hs => C.cauchy d.space d.product hbJ d.cauchy hs,
    C.parametrization d.space d.product hbJ,D.metric,D.complete⟩

include hd in
theorem physical_prefix_smooth :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hbJ
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
    (d.physical_prefix hb hbJ).Smooth := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
  exact (d.physical_prefix hb hbJ).smooth_of_clock (C.smooth_clock hd)

theorem physical_prefix_vacuum :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hbJ
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
    (d.physical_prefix hb hbJ).Vacuum := by
  intro K C
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
  have hv := C.vacuum d.space.slab.metric
    ((d.space.slab.metric.toSmoothMetric.vacuumOn_univ).mpr d.vacuum)
  exact fun p => hv p (mem_univ _)

theorem physical_prefix_data :
    let K := Time.Domain.closedInterval hb
    let C := TimeCut.restrict d.space (K := K) hbJ
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
    let P := d.physical_prefix hb hbJ
    P.param.metric 0 = D.g ∧ P.param.second P.space 0 = D.k := by
  intro K C P
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hbJ
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hbJ
  let s : K := ⟨0,left_mem_Icc.mpr hb.le⟩
  exact ⟨(C.label_metric d.space d.product hbJ s).trans d.initial_metric,
    (C.label_second d.space d.product hbJ s).trans d.initial_second⟩

end Curvature.Development
