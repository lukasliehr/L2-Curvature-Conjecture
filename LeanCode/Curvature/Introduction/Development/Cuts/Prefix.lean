import Curvature.Introduction.Development.Cuts.Basic
import Curvature.Introduction.Development.ClockStrip
import Curvature.Introduction.Development.ObserverTransfer.Cut

/-!
# Observer sums on closed prefixes

The first assertion of `st:fe001-1:cuts`. Use the initial-labelled
restriction, with all equalities on the full time subtype. The
new upper face can lie in the interior of the original spacetime.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Development

open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)
open Time.Forward (closedPrefix closedPrefix_subset)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem closed_prefix (hd : d.Smooth) (ha : d.Admissible) (b : J) (hb : 0 < b.val) :
    let K := closedPrefix b hb
    let hK := closedPrefix_subset b hb
    let C := TimeCut.restrict d.space (K := K.toDomain) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
    let d' := d.restrict (K := K) hK
    d'.Smooth ∧ d'.Admissible ∧
    Temporal.ProductConclusion R (C.metric g) K.toDomain (restricted t K.toDomain)
      ⟨0,K.zero⟩ (d.cutInitial K) (d.product.restrict (K := K.toDomain) hK) ∧
    ∀ u : K,
      let r : J := K.inclusion hK u
      (∀ m, d'.H u m = d.H r m) ∧
      d'.space.secondDerivativeSize u = d.space.secondDerivativeSize r ∧
      d'.radius u = d.radius r := by
  intro K hK C d'
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  let T := C.cutMap d.space d.product hK
  refine ⟨d.smooth_restrict (K := K) hK hd,ha.restrict (K := K) hK,
    (d.clock_strip (K := K) hK hd).2.2.2.1,fun u => ?_⟩
  exact ⟨C.H_eq d.space hK u,T.secondDerivativeSize_eq u,T.radius u 1⟩

end Curvature.Development
