import Curvature.Weighted.Elliptic.Operator.Jets

/-!
# Invariance of the weak scalar Laplacian

For `st:weighted-elliptic-b:energy`(3), take the metric trace of
the corrected weak second derivative. Taking this trace in a basis
and in its image under the transition gives the same scalar. This
uses no extra smoothness of the unknown or of the potential.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Harmonic (metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

namespace Operator
open Chart Atlas
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {u V : M → ℝ} {c d : OpenPartialHomeomorph M X}

local notation "b₀" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ)

theorem hess_axis (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M)
    (u : M → ℝ) {x : X} (hx : x ∈ c.target) (i j : Fin 3) :
    hess g u c x (axis i) (axis j) = hessian (target c) (u ∘ c.symm) x i j -
      ∑ k, RicciCoordinates.Γ (metricMatrix c g) k i j x *
        gradient (target c) (u ∘ c.symm) x k := by
  rw [hess_apply,Graph.applied_sum (first c u x)]
  simp only [first,second,Graph.first_axis,Graph.second_axis,smul_eq_mul]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [RicciCoordinates.Γ_chart (Harmonic.metricMatrix_two hg hc)
    (Harmonic.smooth_metricMatrix hg hc) hx,Harmonic.field_metricMatrix]
  rfl

theorem laplace_trace (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M)
    (u : M → ℝ) {x : X} (hx : x ∈ c.target) :
    Geometric.laplace (target c) (metricMatrix c g) (u ∘ c.symm) x =
      metricTrace (coefficients c g) (hess g u c) x := by
  rw [(hg.chart_metric hc).metricTrace_eq_sum hx b₀,Harmonic.gram_metricMatrix]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  exact (hess_axis hg hc u hx i j).symm

theorem trace_pullback {F : X → X} {G H A B : X → Form X} {S T U : Set X}
    (P : MetricPullbackOn F G H S T U) {x : X} (hx : x ∈ S)
    (he : ∀ a b, A x a b = B (F x) (fderiv ℝ F x a) (fderiv ℝ F x b)) :
    metricTrace G A x = metricTrace H B (F x) := by
  obtain ⟨L,hL⟩ := P.invertible hx
  let e := (b₀).map L.toLinearEquiv
  have hd (i : Fin 3) : fderiv ℝ F x (b₀ i) = e i := by
    rw [← hL]
    exact (Basis.map_apply _ _ _).symm
  have hh : gram (G x) b₀ = gram (H (F x)) e := by
    ext i j
    rw [gram_apply,gram_apply,P.metric x hx,hd,hd]
  rw [P.source.metricTrace_eq_sum (P.subset hx) b₀,P.target.metricTrace_eq_sum (P.mapsTo hx) e,hh]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [he,hd,hd]

theorem laplace_transition (hg : IsRiemannian I g) (hu : LocalScalar 2 u)
    (hc : c ∈ maximalAtlas I ∞ M) (hd : d ∈ maximalAtlas I ∞ M) :
    let P := c.symm.trans d
    Geometric.laplace (target c) (metricMatrix c g) (u ∘ c.symm) =ᵐ[volume.restrict P.source]
      Geometric.laplace (target d) (metricMatrix d g) (u ∘ d.symm) ∘ P := by
  intro P
  filter_upwards [ae_restrict_mem P.open_source.measurableSet,hess_transition hg hu hc hd]
    with x hx he
  rw [Function.comp_apply,laplace_trace hg hc u hx.1,
    laplace_trace hg hd u (P.map_source hx).1]
  exact trace_pullback (pullback hg hc hd) hx he

end Operator
end Curvature.Weighted.Elliptic
