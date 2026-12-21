import Curvature.Introduction.Development.Cuts

/-!
# The original observer sizes on a closed prefix

For Lemmas 1.27 and 1.29 (`st:fe001-1:local`,
`st:fe001-1:propagation`), use the half-space model of the actual
cut, retaining the initial datum and every observer order. The
original spacetime need not itself have that model or a final leaf.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)
open Time.Forward (closedPrefix closedPrefix_subset)
local notation "S" => 𝓘(ℝ,X)
local notation "L" => 𝓡∂ 4
universe u v w z

namespace Propagation

set_option linter.checkUnivs false in
structure CutDevelopment (D : MaximalData.{u}) (b : ℝ) where
  Y : Type z
  [top : TopologicalSpace Y]
  [charts : ChartedSpace TimeCut.Half Y]
  [smooth : IsManifold L ∞ Y]
  [hausdorff : T2Space Y]
  [countable : SecondCountableTopology Y]
  [measurable : MeasurableSpace Y]
  [borel : BorelSpace Y]
  J : Time.Forward
  carrier : J.carrier = Icc 0 b
  t : Y → ℝ
  g : BilinearField L Y
  ι : D.M → Y
  F : ℝ × D.M → Y
  [slices : ∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
  [sliceSmooth : ∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
  dev : Development D L J g t ι F
  clock : dev.Smooth
  admissible : dev.Admissible

namespace CutDevelopment
attribute [instance] top charts smooth hausdorff countable measurable borel slices sliceSmooth

variable {D : MaximalData} {b : ℝ} (P : CutDevelopment D b)

theorem compact : IsCompact (univ : Set P.J) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,image_univ,Subtype.range_coe,P.carrier]
  exact isCompact_Icc

def time {s : ℝ} (hs : s ∈ Icc 0 b) : P.J := ⟨s,P.carrier.ge hs⟩

end CutDevelopment
end Propagation

namespace Development
open Propagation
variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem finite_order_cut (hd : d.Smooth) (ha : d.Admissible) (b : J) (hb : 0 < b.val) :
    ∃ P : CutDevelopment.{u,z} D b.val, ∀ s : P.J, ∀ t : J, s.val = t.val →
      (∀ m : ℕ, P.dev.H s m = d.H t m) ∧ P.dev.radius s = d.radius t := by
  let K := closedPrefix b hb
  let hK := closedPrefix_subset b hb
  let C := TimeCut.restrict d.space (K := K.toDomain) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  obtain ⟨hd',ha',_,hh⟩ := d.closed_prefix hd ha b hb
  let P : CutDevelopment.{u,z} D b.val := {
    Y := Cut t K.toDomain
    J := K
    carrier := rfl
    t := restricted t K.toDomain
    g := C.metric g
    ι := d.cutInitial K
    F := d.product.restrict (K := K.toDomain) hK
    dev := d.restrict (K := K) hK
    clock := hd'
    admissible := ha' }
  refine ⟨P,fun s u he => ?_⟩
  have heq : u = K.inclusion hK s := Subtype.ext he.symm
  subst u
  exact ⟨(hh s).1,(hh s).2.2⟩

end Development
end Curvature
