import Curvature.Introduction.Development.Shift.Assembly
import Curvature.Introduction.Development.Shift.Geometry

/-!
# Restriction with optional translation of the clock and labels

Lemma 137.9 (`st:main:restriction`). For the original initial labels use
`Development.restrict`, `Development.smooth_restrict` and
`Development.Admissible.restrict`. For any retained interval with a
minimum, `Development.shift` gives the smooth development with the new
labels. Smoothness of the old normal product follows already from
smoothness of the old clock.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf shiftedClock shiftedCharts shiftedManifold)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D D' : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

/-- The metric is the induced cut metric, the real clock is translated
by the chosen minimum and the two smooth maps are specified on points.
Admissibility of the old development suffices for the new one. -/
theorem shift (hd : d.Smooth) (K : Time.Domain) (hK : K.carrier ⊆ J.carrier)
    {s : J} (hs : IsLeast K.carrier s.val)
    (e : D'.M ≃ₘ^∞⟮S,S⟯ Leaf J.toDomain t s)
    (hg : inducedField S S e (inducedField S I (Temporal.inclusion J.toDomain t s) g) = D'.g)
    (hb : inducedField S S e (d.space.spacelike s).k = D'.k) :
    let C := TimeCut.restrict d.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    letI := shiftedCharts (t := restricted t K) hs
    letI := shiftedManifold (t := restricted t K) hs
    let u := shiftedClock (restricted t K) s.val
    let L := K.rebase hs
    ∃ (ι' : D'.M → Cut t K) (G : ℝ × D'.M → Cut t K)
      (d' : Development D' R L (C.metric g) u ι' G),
      d'.Smooth ∧ Temporal.ProductConclusion R (C.metric g) L.toDomain u ⟨0,L.zero⟩ ι' G ∧
      (∀ y, (ι' y).val = (e y).val) ∧
      (∀ (τ : L) y, (G (τ.val,y)).val = F (s.val + τ.val,(d.slice s).symm (e y))) ∧
      (∀ p : Cut t K, d'.product.homeo.symm p =
        (d'.space.time p,(e.trans (d.slice s).symm).symm (d.product.label p.val))) ∧
      (d.Admissible → d'.Admissible) := by
  let C := TimeCut.restrict d.space (K := K) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  letI := shiftedCharts (t := restricted t K) hs
  letI := shiftedManifold (t := restricted t K) hs
  let B := C.temporalSpace d.space hK
  let P := C.parametrization d.space d.product hK
  let T := (C.cutMap d.space d.product hK).trans (B.shiftMap hs)
  have hc := B.shifted_cauchy hs
    (fun _ hr => C.cauchy d.space d.product hK d.cauchy hr)
  have hv := C.vacuum d.space.slab.metric
    ((d.space.slab.metric.toSmoothMetric.vacuumOn_univ).mpr d.vacuum)
  refine Temporal.Space.CutMap.develop d (K := K.rebase hs) T
    (Temporal.smooth_shiftedClock (C.smooth_clock hd) s.val)
    (fun p => hv p (mem_univ _)) hc ?_ ?_ (Subtype.ext (add_zero s.val)) e hg hb
  · intro p
    exact (B.shifted_lapse s.val p).trans (C.lapse d.space.slab.metric d.space.slab.clock p)
  · intro x
    exact ⟨_,B.shifted_orbit hs (P.orbit x),
      fun τ => d.product.restrict_val (K := K) hK (K.oldTime hs τ).property x⟩

end Curvature.Development
