import Curvature.Registration.Global.Inputs.Initial
import Curvature.Introduction.Development.Slabs
import Curvature.Introduction.Development.VolumeContinuity

/-!
# Inputs from a smooth admissible development

Lemma 137.28 (`st:main-apriori-input:bounds`). The statements apply
on any forward interval, hence also the prescribed closed and
half-open intervals. Smoothness supplies the actual maximal strips.
Admissibility is used separately to obtain (L), finiteness and
continuity, and the initial estimate comes from the datum.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
local notation "S₃" => 𝓘(ℝ,X)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
universe u v w z

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

attribute [local instance] Temporal.Space.leaf_countable

theorem conditionL_of_admissible (ha : d.Admissible) : d.ConditionL := by
  intro s
  have hc : Continuous (d.secondLength s) := (d.maximal_vacuum s).continuous_kLength
  exact ⟨⟨hc.aestronglyMeasurable,(d.curvature_continuity ha).2.2 s⟩,d.leaf_cutoffs s⟩

theorem apriori_inputs (ha : d.Admissible) :
    d.ConditionL ∧
    (∀ s : J, d.curvatureSize s < ⊤ ∧ d.radius s < ⊤) ∧
    Continuous (fun s : J => (d.curvatureSize s).toReal) ∧
    Continuous (fun s : J => (d.radius s).toReal) ∧
    d.curvatureSize ⟨0,J.zero⟩ ≤ 19 * D.P 0 := by
  obtain ⟨hc,hc',_⟩ := d.curvature_continuity ha
  obtain ⟨hr,hr'⟩ := d.volume_continuity ha
  exact ⟨d.conditionL_of_admissible ha,fun s => ⟨hc s,(hr s).2⟩,hc',hr',
    d.initial_curvature_bound⟩

open TimeCut (leafCharts leafManifold restricted)

theorem apriori_bounds (hd : d.Smooth) (ha : d.Admissible) :
    (∀ {a b : ℝ} (hab : a < b) (hK : Icc a b ⊆ J.carrier),
      let K := Time.Domain.closedInterval hab
      let C := TimeCut.restrict d.space (K := K) hK
      letI := C.charts
      letI := C.manifold
      letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
      letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
      MaximalSlab (C.metric g) K (restricted t K) a b (C.temporalSpace d.space hK).slab.orientation) ∧
    d.ConditionL ∧
    (∀ s : J, d.curvatureSize s < ⊤ ∧ d.radius s < ⊤) ∧
    Continuous (fun s : J => (d.curvatureSize s).toReal) ∧
    Continuous (fun s : J => (d.radius s).toReal) ∧
    d.curvatureSize ⟨0,J.zero⟩ ≤ 19 * D.P 0 :=
  ⟨fun hab hK => d.maximal_slab hd hab hK,d.apriori_inputs ha⟩

end Curvature.Development
