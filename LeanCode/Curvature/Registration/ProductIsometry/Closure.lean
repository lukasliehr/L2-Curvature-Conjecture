import Curvature.Registration.ProductIsometry.Smooth

/-!
# Continuity of the labelled metric and lapse at attained faces

For `st:P0-match:causal:local` and `st:zp-s030:strip`, compare real
components in the same fixed label chart. Continuity within each
original interval suffices on any retained domain.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X metricMatrix)

local notation "S" => 𝓘(ℝ,X)
variable {L : Type*} [TopologicalSpace L] [ChartedSpace X L] [IsManifold S ∞ L]

theorem forms_equal {G H : BilinearField S L}
    (he : ∀ χ ∈ maximalAtlas S ∞ L, ∀ y ∈ χ.target, ∀ i j,
      metricMatrix χ G y i j = metricMatrix χ H y i j) : G = H := by
  funext x
  let χ := chartAt X x
  have ha : χ ∈ maximalAtlas S ∞ L := chart_mem_maximalAtlas x
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hh : (G x).toBilinForm = (H x).toBilinForm := by
    apply LinearMap.BilinForm.ext_basis (Atlas.coordinateBasis ha hx Initial.basis)
    intro i j
    have hi := he χ ha _ (χ.map_source hx) i j
    rw [metricMatrix,metricMatrix,Matrix.of_apply,Matrix.of_apply,
      Atlas.coefficients_apply ha hx,Atlas.coefficients_apply ha hx] at hi
    simpa only [ContinuousLinearMap.toBilinForm_apply,Atlas.coordinateBasis_apply,
      Initial.basis,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,Sobolev.axis] using hi
  ext u v
  exact congrArg (fun B : LinearMap.BilinForm ℝ (TangentSpace S x) => B u v) hh

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ N]
    {J J' : Time.Domain} {g : BilinearField I M} {f : BilinearField I' N}
    {t : M → ℝ} {u : N → ℝ} {F : ℝ × L → M} {G : ℝ × L → N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' u s)] [∀ s : J', IsManifold S ∞ (Leaf J' u s)]
    (P : Parametrization I g J t F) (Q : Parametrization I' f J' u G)
    (h : Space I g J t) (k : Space I' f J' u)
    {U V : Set ℝ} (hU : U ⊆ J.carrier) (hU' : U ⊆ J'.carrier)
    (hs : V ⊆ U) (hc : U ⊆ closure V)

include h k hU hU' hs hc

theorem metric_closure (he : EqOn P.metric Q.metric V) : EqOn P.metric Q.metric U := by
  intro r hr
  apply forms_equal
  intro χ hχ y hy i j
  have hm : EqOn (fun s => P.G χ (s,y) i j) (fun s => Q.G χ (s,y) i j) V :=
    fun s hv => congrArg (fun B => metricMatrix χ B y i j) (he hv)
  exact hm.of_subset_closure
    (fun s ht => (P.metric_time h hχ (z := (s,y)) ⟨hU ht,hy⟩ i j).continuousWithinAt.mono hU)
    (fun s ht => (Q.metric_time k hχ (z := (s,y)) ⟨hU' ht,hy⟩ i j).continuousWithinAt.mono hU')
    hs hc hr

theorem second_closure (he : EqOn (P.second h) (Q.second k) V) :
    EqOn (P.second h) (Q.second k) U := by
  intro r hr
  apply forms_equal
  intro χ hχ y hy i j
  have hm : EqOn (fun s => P.K h χ (s,y) i j) (fun s => Q.K k χ (s,y) i j) V :=
    fun s hv => congrArg (fun B => metricMatrix χ B y i j) (he hv)
  exact hm.of_subset_closure
    (fun s ht => (P.second_time h hχ (z := (s,y)) ⟨hU ht,hy⟩ i j).continuousWithinAt.mono hU)
    (fun s ht => (Q.second_time k hχ (z := (s,y)) ⟨hU' ht,hy⟩ i j).continuousWithinAt.mono hU')
    hs hc hr

theorem coefficients_closure (he : ∀ r ∈ V, P.metric r = Q.metric r ∧
    ∀ x, P.rate x r = Q.rate x r) :
    ∀ r ∈ U, P.metric r = Q.metric r ∧ ∀ x, P.rate x r = Q.rate x r := by
  intro r hr
  refine ⟨P.metric_closure Q h k hU hU' hs hc (fun _ hv => (he _ hv).1) hr,fun x => ?_⟩
  have hm : EqOn (P.rate x) (Q.rate x) V := fun _ hv => (he _ hv).2 _
  exact hm.of_subset_closure ((P.rate_positive h x).continuous.mono hU)
    ((Q.rate_positive k x).continuous.mono hU') hs hc hr

end Curvature.Temporal.Parametrization
