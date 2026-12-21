import Curvature.Geometry.Temporal.Gauss.Labels
import Curvature.Geometry.DifferentialBianchi.Trace
import Curvature.Hypersurface.SignedTraces

/-!
# Contractions in a label chart

The mean is the trace of the raised second form. Raising its first slot
commutes with the spatial chart differential, so the quadratic term is
the contraction on the tangent space of the label manifold.

See `st:fd010-1:normal-consequences`.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal.Parametrization
open Harmonic (X)
open Chart Atlas

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [IsManifold S ∞ N] (P : Parametrization I g J t F) (h : Space I g J t)
    {x : N} {χ : OpenPartialHomeomorph N X}

theorem mean_coordinates (s : J) (hχ : χ ∈ maximalAtlas S ∞ N) (hx : x ∈ χ.source) :
    P.mean h s x = traceL ((coefficients χ (P.metric s.val) (χ x)).inverse.comp
      (coefficients χ (P.second h s.val) (χ x))) := by
  let b := Initial.basis
  have hg := P.riemannian h s
  change Initial.trace hg (P.second h s.val) x =
    metricTrace (coefficients χ (P.metric s.val)) (coefficients χ (P.second h s.val)) (χ x)
  rw [(hg.chart_metric hχ).metricTrace_eq_sum (χ.map_source hx) b,
    Initial.trace_components _ _ (coordinateBasis hχ hx b)]
  simp only [Initial.inverseGram,hg.gram_in_chart hχ hx]
  simp only [coefficients_apply hχ hx,coordinateBasis_apply]

theorem shape_coordinates (s : J) (hχ : χ ∈ maximalAtlas S ∞ N) (hx : x ∈ χ.source)
    (v : TangentSpace S x) :
    (coefficients χ (P.metric s.val) (χ x)).inverse
        (coefficients χ (P.second h s.val) (χ x) (differential hχ hx v)) =
      differential hχ hx ((P.metric s.val x).inverse (P.second h s.val x v)) := by
  have hg := P.riemannian h s
  have hi := (hg.chart_metric hχ).invertible _ (χ.map_source hx)
  apply hi.injective
  rw [hi.self_apply_inverse]
  apply ContinuousLinearMap.ext
  intro w
  rw [coefficients_apply hχ hx,coefficients_apply hχ hx,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply,
    (hg.invertible x).self_apply_inverse]

omit [FiniteDimensional ℝ E] [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] [IsManifold S ∞ N] in
include P in
theorem label_direction (s : J) (hχ : χ ∈ maximalAtlas S ∞ N) (hx : x ∈ χ.source)
    {a : M} (ha : F (s.val,x) ∈ (extChartAt I a).source) (u : TangentSpace S x) :
    labelD I F χ a (s.val,χ x) (differential hχ hx u) =
      chartD I a (F (s.val,x)) (mfderiv S I (ambient F s.val) x u) := by
  have hz : (s.val,χ x) ∈ region I J F χ a :=
    ⟨⟨s.property,χ.map_source hx⟩,by simp only [mem_preimage,inLabels,χ.left_inv hx]; exact ha⟩
  have he := P.label_deriv hχ hz (differential hχ hx u)
  have he' : (mfderiv S S χ.symm (χ x) (differential hχ hx u) : X) = u :=
    (differential hχ hx).symm_apply_apply u
  rw [labelD,he]
  simp only [inLabels,he']
  exact congrArg (fun y => chartD I a (F (s.val,y)) (mfderiv S I (ambient F s.val) y u))
    (χ.left_inv hx)

end Curvature.Temporal.Parametrization
