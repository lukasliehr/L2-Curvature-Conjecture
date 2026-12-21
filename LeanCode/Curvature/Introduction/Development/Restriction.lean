import Curvature.Introduction.Development.Basic
import Curvature.Geometry.TimeCut.Restriction
import Curvature.Geometry.TimeCut.Transport

/-!
# Initial-labelled restriction of a normalized development

Definition 137.3. The cut carries the original points with the clock
value in the smaller interval. Use the same charted cut and leaf atlas
for the metric, vacuum equation, time orientation and Cauchy test.

See `st:main:development`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf Space Parametrization ambient)

local notation "S" => 𝓘(ℝ,X)

namespace Development
open TimeCut (Cut restricted leafCharts leafManifold)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)
variable {K : Time.Forward} (hK : K.carrier ⊆ J.carrier)
local notation "R" => (𝓡∂ 4)

include d in
theorem initial_clock (x : D.M) : t (ι x) = 0 := by
  rw [← d.initial x,d.product.level 0 J.zero]

def cutInitial (d : Development D I J g t ι F) (K : Time.Forward) (x : D.M) :
    Cut t K.toDomain :=
  ⟨ι x,show t (ι x) ∈ K.carrier by rw [d.initial_clock]; exact K.zero⟩

theorem restrict :
    let C := TimeCut.restrict d.space (K := K.toDomain) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
    Development D R K (C.metric g) (restricted t K.toDomain) (d.cutInitial K)
      (d.product.restrict (K := K.toDomain) hK) := by
  let C := TimeCut.restrict d.space (K := K.toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  let H := C.temporalSpace d.space hK
  let P := C.parametrization d.space d.product hK
  refine ⟨H,?_,H.boundary_eq,fun _ hs => C.cauchy d.space d.product hK d.cauchy hs,
    fun s => C.leaf_complete d.space hK s (d.complete _),
    fun s => C.leaf_maximal d.space d.product hK s (d.maximal _),
    fun s => C.leaf_lapse d.space hK s (d.asymptotic _), P,?_,?_,?_⟩
  · have hv := C.vacuum d.space.slab.metric
      ((d.space.slab.metric.toSmoothMetric.vacuumOn_univ).mpr d.vacuum)
    exact fun p => hv p (mem_univ _)
  · intro x
    exact Subtype.ext ((d.product.restrict_val (K := K.toDomain) hK K.zero x).trans (d.initial x))
  · exact (C.label_metric d.space d.product hK ⟨0,K.zero⟩).trans d.initial_metric
  · exact (C.label_second d.space d.product hK ⟨0,K.zero⟩).trans d.initial_second

theorem smooth_restrict (hd : d.Smooth) :
    let C := TimeCut.restrict d.space (K := K.toDomain) hK
    letI := C.charts
    SmoothScalar R (restricted t K.toDomain) :=
  (TimeCut.restrict d.space (K := K.toDomain) hK).smooth_clock hd

end Development
end Curvature
