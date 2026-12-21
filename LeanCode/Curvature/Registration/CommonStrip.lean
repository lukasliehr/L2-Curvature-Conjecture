import Curvature.Registration.CommonStrip.Agreement
import Curvature.Registration.ProductIsometry
import Curvature.Registration.Restart

/-!
# Complete-strip matching in the original normal labels

Lemma 28.13 (`st:zp-s030:strip`). The two ambient carriers and models
are independent. At any common time with a later common time the
finiteness condition can use either intrinsic data or ambient observer
size, on either development. The comparison map is precisely the
composition of the first cut product and the inverse of the second.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open TimeCut (Cut leafCharts leafManifold)

local notation "S" => 𝓘(ℝ,X)
variable {D : MaximalData}
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)
variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d' : Development D I' J' g' t' ι' F')

variable (hd : d.Smooth) (ha : d.Admissible) (hd' : d'.Smooth) (ha' : d'.Admissible)
    (h : d.CommonFiniteness d')
include hd ha hd' ha' h

/-- Agreement of both metric blocks on the whole common time interval,
in particular on each of its attained faces. -/
theorem common_product : ∀ r ∈ (J.common J').carrier,
    d.product.metric r = d'.product.metric r ∧ ∀ x, d.product.rate x r = d'.product.rate x r :=
  d.common_agreement_of_restarts d' ha ha' h
    (d.restart_agreement D.forms d' hd ha hd' ha')

theorem common_second (r : ℝ) (hr : r ∈ (J.common J').carrier) :
    d.product.second d.space r = d'.product.second d'.space r :=
  d.common_second_of_agreement d' (d.common_product d' hd ha hd' ha' h) r hr

/-- Smooth isometry on the two cuts, from the second development to
the first. The isomorphism records the clock and initial label equations. -/
theorem common_strip :
    let K := J.common J'
    let hK := J.common_left J'
    let hK' := J.common_right J'
    let A := TimeCut.restrict d.space (K := K.toDomain) hK
    let B := TimeCut.restrict d'.space (K := K.toDomain) hK'
    letI := A.charts
    letI := A.manifold
    letI := B.charts
    letI := B.manifold
    letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
    letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
    letI := leafCharts (t := t') (K := K.toDomain) (J := J'.toDomain) hK'
    letI := leafManifold (t := t') (K := K.toDomain) (J := J'.toDomain) hK'
    let dA := d.restrict (K := K) hK
    let dB := d'.restrict (K := K) hK'
    ∃ ψ : Isomorphism dB dA,
      ⇑ψ.map = dA.product.homeo ∘ dB.product.homeo.symm ∧
      ∀ (s : K) x, ψ.map (dB.product.homeo (s,x)) = dA.product.homeo (s,x) := by
  intro K hK hK' A B
  letI := A.charts
  letI := A.manifold
  letI := B.charts
  letI := B.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafCharts (t := t') (K := K.toDomain) (J := J'.toDomain) hK'
  letI := leafManifold (t := t') (K := K.toDomain) (J := J'.toDomain) hK'
  intro dA dB
  have he := d.common_product d' hd ha hd' ha' h
  obtain ⟨ψ,hψ⟩ := d.product_isometry d' K hK hK' hd hd' (fun r hr => he r (interior_subset hr))
  refine ⟨ψ,?_,hψ⟩
  funext p
  obtain ⟨⟨s,x⟩,rfl⟩ := dB.product.homeo.surjective p
  rw [Function.comp_apply,dB.product.homeo.symm_apply_apply]
  exact hψ s x

end Curvature.Development
