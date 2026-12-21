import Curvature.Weighted.Elliptic.Gluing
import Curvature.Weighted.GeometricOps
import Curvature.Graph.WeakCoordinates
import Curvature.Geometry.DifferentialBianchi.Trace

/-!
# Scalar weak jets on overlapping charts

Definition 16.20(3) (`st:weighted-elliptic-b:energy`). The
change-of-coordinates theorem applies on the actual overlap.
Keep the original derivative representatives, restricting only
their weak identities. Their Christoffel corrections cancel the
inhomogeneous term of the weak second derivative.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Distributions Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Sobolev (axis)
open Harmonic (metricMatrix volumeMeasure)
local notation "I" => 𝓘(ℝ,X)

namespace Operator
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {g : BilinearField I M} {u V : M → ℝ} {c d : OpenPartialHomeomorph M X}

def first (c : OpenPartialHomeomorph M X) (u : M → ℝ) :=
  Graph.first (target c) (u ∘ c.symm)

def second (c : OpenPartialHomeomorph M X) (u : M → ℝ) :=
  Graph.second (target c) (u ∘ c.symm)

omit [IsManifold I ∞ M] in
theorem weak_restrict (hu : LocalScalar 2 u) (hc : c ∈ maximalAtlas I ∞ M)
    {Ω : Region} (he : Ω ≤ target c) :
    Graph.WeakTwo Ω 2 (u ∘ c.symm) (first c u) (second c u) := by
  have hw : Graph.LocalW2 (target c) 2 (u ∘ c.symm) :=
    fun α ha => (hu c hc).exists_deriv ⟨α,ha⟩
  have h := hw.weakTwo
  exact ⟨⟨h.value.mono he,fun i => (h.first i).mono he,
    fun i => (h.weak i).restrict he⟩,fun i j => (h.second i j).mono he,
    fun i j => (h.hessian i j).restrict he⟩

omit [IsManifold I ∞ M] in
theorem jets (hu : LocalScalar 2 u) (hc : c ∈ maximalAtlas I ∞ M)
    (hd : d ∈ maximalAtlas I ∞ M) :
    let P := c.symm.trans d
    ∀ᵐ x ∂volume.restrict P.source, first c u x = Graph.compFirst P (first d u) x ∧
      second c u x = Graph.compSecond P (first d u) (second d u) x := by
  intro P
  have h := weak_restrict hu hc (Ω := Graph.src P) (fun _ hx => hx.1)
  have h' := (weak_restrict hu hd (Ω := Graph.tgt P) (fun _ hx => hx.1)).comp
    (P := P) le_rfl (transition hc hd) ((transition hd hc).of_le (by simp))
  have he : u ∘ c.symm =ᵐ[volume.restrict P.source] (u ∘ d.symm) ∘ P := by
    filter_upwards [ae_restrict_mem P.open_source.measurableSet] with x hx
    change u (c.symm x) = u (d.symm (d (c.symm x)))
    rw [d.left_inv (show c.symm x ∈ d.source from hx.2)]
  filter_upwards [ae_all_iff.mpr fun i => (h.weak i).eq_of_source (h'.weak i) he,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (h.hessian i j).eq_of_source (h'.hessian i j) he] with x hx hy
  exact ⟨Graph.axis_ext hx,Graph.axis_ext fun i => Graph.axis_ext (hy i)⟩

open Chart Atlas

theorem pullback (hg : IsRiemannian I g) (hc : c ∈ maximalAtlas I ∞ M)
    (hd : d ∈ maximalAtlas I ∞ M) :
    let P := c.symm.trans d
    MetricPullbackOn P (coefficients c g) (coefficients d g)
      P.source P.source d.target := by
  intro P
  refine ⟨(hg.chart_metric hc).mono P.open_source (fun _ hx => hx.1),hg.chart_metric hd,
    transition hc hd,P.open_source.uniqueDiffOn,Subset.rfl,
    fun _ hx => (P.map_source hx).1,rfl,?_⟩
  intro x hx a b
  have hh := coefficients_transition hc (c.map_target hx.1) hd hx.2 g a b
  rw [c.right_inv hx.1] at hh
  exact hh

def hess (g : BilinearField I M) (u : M → ℝ) (c : OpenPartialHomeomorph M X) (x : X) :
    Form X :=
  second c u x - (ContinuousLinearMap.compL ℝ X X ℝ (first c u x)).comp
    (christoffel (coefficients c g) x)

omit [IsManifold I ∞ M] in
theorem hess_apply (g : BilinearField I M) (u : M → ℝ) (c : OpenPartialHomeomorph M X)
    (x a b : X) :
    hess g u c x a b = second c u x a b -
      first c u x (christoffel (coefficients c g) x a b) := rfl

theorem hess_transition (hg : IsRiemannian I g) (hu : LocalScalar 2 u)
    (hc : c ∈ maximalAtlas I ∞ M) (hd : d ∈ maximalAtlas I ∞ M) :
    let P := c.symm.trans d
    ∀ᵐ x ∂volume.restrict P.source, ∀ a b,
      hess g u c x a b = hess g u d (P x) (fderiv ℝ P x a) (fderiv ℝ P x b) := by
  intro P
  have H := pullback hg hc hd
  filter_upwards [ae_restrict_mem P.open_source.measurableSet,jets hu hc hd] with x hx hj
  intro a b
  rw [hess_apply,hess_apply,hj.1,hj.2,Graph.compFirst_apply,Graph.compSecond_apply,
    H.christoffel_map hx,map_add]
  ring

end Operator
end Curvature.Weighted.Elliptic
