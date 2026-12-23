import Curvature.Introduction.Assembly.LabelledSpacetime
import Curvature.Introduction.Development.Atlas
import Curvature.Registration.CommonStrip.Propagation

/-!
# Comparison records and labelled clock isomorphisms

Definition 1.11 (`st:zp-s001:comparison`). The record contains its own
carrier, model and forward interval in arbitrary universes, and one
weighted continuous end atlas over its whole interval. No product is a
field. Isomorphisms are taken between the two cuts over the common
interval and use only the temporal and initial fields.
-/

open Filter Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

universe u a b c

set_option linter.checkUnivs false in
/-- A comparison of the labelled datum `D`. The carrier and its model
are fields, so their universes are independent of the datum. -/
structure Comparison (D : MaximalData.{u}) where
  E : Type a
  H : Type b
  M : Type c
  [normed : NormedAddCommGroup E]
  [real : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [model : TopologicalSpace H]
  [topology : TopologicalSpace M]
  [charts : ChartedSpace H M]
  I : ModelWithCorners ℝ E H
  [manifold : IsManifold I ∞ M]
  [hausdorff : T2Space M]
  [countable : SecondCountableTopology M]
  J : Time.Forward
  g : BilinearField I M
  t : M → ℝ
  [slices : ∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
  [sliceSmooth : ∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
  ι : D.M → M
  fields : LabelledSpacetime D I J g t ι
  atlas : fields.space.EndAtlas univ
  weighted : atlas.WeightedContinuous

namespace Comparison

attribute [instance] normed real finite model topology charts manifold hausdorff countable
  slices sliceSmooth

variable {D : MaximalData.{u}} (C : Comparison.{u,a,b,c} D)

instance : MeasurableSpace C.M := borel C.M
instance : BorelSpace C.M := ⟨rfl⟩

/-- The normalized development derived from the record. -/
theorem development : Development D C.I C.J C.g C.t C.ι C.fields.product := C.fields.development

theorem smooth : C.development.Smooth := C.fields.clock

/-- The whole interval is a chart window about each of its points. -/
theorem admissible : C.development.Admissible := fun s =>
  ⟨⟨univ,⟨s,mem_univ s⟩,ordConnected_univ,isOpen_univ⟩,mem_univ s,C.atlas,C.weighted⟩

/-- The inverse of each slice chart is the inverse of the ambient chart
at the same time. -/
theorem slice_inverse (s : (univ : Set C.J)) (x : Weighted.exterior 1) :
    (C.atlas.inverse s x).val = (C.atlas.homeo.symm (s,x)).val := C.atlas.inverse_val s x

end Comparison

namespace LabelledSpacetime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (h : LabelledSpacetime D I J g t ι)
variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (h' : LabelledSpacetime D I' J' g' t' ι')

/-- The labelled clock isomorphisms over the common interval `J ∩ J'`.
Both cuts carry their induced charts, metrics, clocks and labels. -/
def ClockIsomorphism : Type _ :=
  let K := J.common J'
  let hK := J.common_left J'
  let hK' := J.common_right J'
  let C := TimeCut.restrict h.space (K := K.toDomain) hK
  let C' := TimeCut.restrict h'.space (K := K.toDomain) hK'
  letI := C.charts
  letI := C.manifold
  letI := C'.charts
  letI := C'.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafCharts (t := t') (K := K.toDomain) (J := J'.toDomain) hK'
  letI := leafManifold (t := t') (K := K.toDomain) (J := J'.toDomain) hK'
  Development.Isomorphism (h.development.restrict (K := K) hK)
    (h'.development.restrict (K := K) hK')

/-- An isomorphism is a diffeomorphism of the cuts, smooth in the local
extension sense in both directions, with the three displayed equations. -/
theorem clockIsomorphism_iff :
    let K := J.common J'
    let C := TimeCut.restrict h.space (K := K.toDomain) (J.common_left J')
    let C' := TimeCut.restrict h'.space (K := K.toDomain) (J.common_right J')
    letI := C.charts
    letI := C.manifold
    letI := C'.charts
    letI := C'.manifold
    Nonempty (h.ClockIsomorphism h') ↔
      ∃ Ψ : Cut t K.toDomain ≃ₘ^∞⟮R,R⟯ Cut t' K.toDomain,
        HasChartExtensions R R Ψ ∧ HasChartExtensions R R Ψ.symm ∧
        inducedField R R Ψ (C'.metric g') = C.metric g ∧
        restricted t' K.toDomain ∘ Ψ = restricted t K.toDomain ∧
        Ψ ∘ h.development.cutInitial K = h'.development.cutInitial K := by
  intro K C C'
  let hK := J.common_left J'
  let hK' := J.common_right J'
  letI := C.charts
  letI := C.manifold
  letI := C'.charts
  letI := C'.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafCharts (t := t') (K := K.toDomain) (J := J'.toDomain) hK'
  letI := leafManifold (t := t') (K := K.toDomain) (J := J'.toDomain) hK'
  constructor
  · rintro ⟨ψ⟩
    refine ⟨ψ.map,ψ.forward,ψ.inverse,?_,ψ.clock,ψ.labelled⟩
    funext p
    ext u v
    exact ψ.metric p u v
  · rintro ⟨Ψ,hf,hi,hm,hc,hl⟩
    refine ⟨⟨Ψ,hf,hi,fun p u v => ?_,hc,hl⟩⟩
    exact congrArg (fun q : BilinearField R (Cut t K.toDomain) => q p u v) hm

end LabelledSpacetime
end Curvature
