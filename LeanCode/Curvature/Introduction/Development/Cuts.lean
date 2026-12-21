import Curvature.Introduction.Development.Cuts.Translate
import Curvature.Introduction.Development.LeafData

/-!
# Observer sums on initial and translated cuts

For `st:fe001-1:cuts`, `closed_prefix` gives the initial-labelled
development through any positive time. The translated development
below uses the original full leaf as its initial datum. Every order
is compared on the same cut, including both ends of the indicated
closed segment.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace Curvature.Development

open Harmonic (X)
open Temporal (Leaf shiftedClock shiftedCharts shiftedManifold)
open TimeCut (Cut restricted leafCharts leafManifold)
open Time.Forward (suffix suffix_subset suffix_least fromTime originalTime)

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

theorem translated_cut (hd : d.Smooth) (ha : d.Admissible) (s b : J) (hsb : s < b) :
    let K := suffix s b hsb
    let hK := suffix_subset s b hsb
    let hs := suffix_least s b hsb
    let C := TimeCut.restrict d.space (K := K) hK
    letI := C.charts
    letI := C.manifold
    letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
    letI := shiftedCharts (t := restricted t K) hs
    letI := shiftedManifold (t := restricted t K) hs
    let u := shiftedClock (restricted t K) s.val
    let L := fromTime s b hsb
    Icc 0 (b.val - s.val) ⊆ L.carrier ∧
    ∃ (ι' : (d.datum s).M → Cut t K) (G : ℝ × (d.datum s).M → Cut t K)
      (d' : Development (d.datum s) R L (C.metric g) u ι' G),
      d'.Smooth ∧ d'.Admissible ∧
      Temporal.ProductConclusion R (C.metric g) L.toDomain u ⟨0,L.zero⟩ ι' G ∧
      (∀ y : Leaf J.toDomain t s, (ι' y).val = y.val) ∧
      (∀ (τ : L) (y : Leaf J.toDomain t s),
        (G (τ.val,y)).val = F (s.val + τ.val,(d.slice s).symm y)) ∧
      ∀ τ : L, (∀ m, d'.H τ m = d.H (originalTime s b hsb τ) m) ∧
        d'.radius τ = d.radius (originalTime s b hsb τ) := by
  obtain ⟨ι',G,d',hd',ha',hp,hi,hg⟩ := d.restart ha hd s b hsb
  exact ⟨Time.Forward.fromTime_segment s b hsb,ι',G,d',hd',ha',hp,hi,hg,
    d.translated_sizes s b hsb d'⟩

end Curvature.Development
