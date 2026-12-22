import Curvature.Initial.GraphMeasures.Bounds
import Curvature.Initial.MeasurableScale
import Curvature.Initial.StripParabolic.Coefficients
import Curvature.Geometry.Bochner.Scalar
import Curvature.Measure.Divergence.Weight

/-!
# Density form of the graph Laplacian

Use the Levi-Civita connection and the horizontal Gram matrix
on each individual leaf. The ordinary coordinate derivative acts
on the entire weighted flux.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Distributions SchwartzMap InnerProductSpace Real
noncomputable section

namespace Curvature.Initial.StripParabolic
open Parabolic.Graph (Plane Label)
open Sobolev (Hs L2Class axis)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Measurable (testMap)
open PlanarMultipliers (Core)
open Horizontal.FourierDerivative (part)
open Continuity (times box)

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Frobenius
open RicciCoordinates (Mat form field)
open Parabolic.Graph (Field metric)
open Continuity (rho)
open Chart (scalarGradient scalarLaplace traceL christoffel)
open MeasurableScale (Data)

def partialY (i : Fin 2) (p : Plane → ℝ) (y : Plane) := fderiv ℝ p y (axis i)

def leaf (g : Field) (f p : Label → ℝ) (w : Label) :=
  scalarLaplace (field (fun z => metric g f (w.1,z))) (fun z => p (w.1,z)) w.2

def vector (g : Field) (f p : Label → ℝ) (i : Fin 2) (w : Label) :=
  rho g f w * ∑ j, (metric g f w)⁻¹ i j * partialY j (fun z => p (w.1,z)) w.2

variable {γ : Plane → Mat 2} (hg : Chart.IsMetricOn (field γ) univ)
    {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)

include hg in
theorem component (y : Plane) (i : Fin 2) :
    scalarGradient (field γ) q y i = ∑ j, (γ y)⁻¹ i j * partialY j q y := by
  have he := hg.coord_inverse_gram (mem_univ y) (RicciCoordinates.basis 2)
    (scalarGradient (field γ) q y) i
  rw [hg.scalarGradient_pairing _ (mem_univ y)] at he
  simpa only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,field,
    RicciCoordinates.gram_form] using! he

include hg hq in
theorem weighted_trace (y : Plane) :
    metricDensity (EuclideanSpace.basisFun (Fin 2) ℝ) (field γ y) * scalarLaplace (field γ) q y =
      traceL (fderiv ℝ (fun z =>
        metricDensity (EuclideanSpace.basisFun (Fin 2) ℝ) (field γ z) •
          scalarGradient (field γ) q z) y) := by
  have hd := ((hg.smooth_scalarGradient hq.contDiffOn).contDiffAt
    (isOpen_univ.mem_nhds (mem_univ y))).differentiableAt (by simp)
  rw [mul_comm,← hg.divergence_density (mem_univ y) _ hd,scalarLaplace,Chart.metricTrace]
  congr 2
  ext1 v
  rw [add_apply,hg.christoffel_symm (mem_univ y)]
  exact (hg.scalarGradient_deriv hq.contDiffOn (mem_univ y) v).symm

variable {r s : ℝ} {g : Field} {f dt p : Label → ℝ}
    (h : GraphMeasures.Data r g f dt) (hp : Data r p) (hs : s ∈ times r)

include h hs in
theorem metric_on :
    Chart.IsMetricOn (field (fun y => metric g f (s,y))) univ := by
  let G := fun y => metric g f (s,y)
  have he : G = EntireGraph.induced 1 g (fun y => f (s,y)) := by
    funext y
    simp only [EntireGraph.induced,Local.rotate,Matrix.transpose_one,Matrix.one_mul,
      Matrix.mul_one,euclideanOperator_one,h.gradient_eq hs]
    rfl
  change Chart.IsMetricOn (field G) univ
  rw [he]
  exact EntireGraph.induced_metric (by simp) h.definite (h.spatial hs) h.metric

include h hp hs in
theorem volume_laplace (y : Plane) :
    rho g f (s,y) * leaf g f p (s,y) =
      ∑ i, partialY i (fun z => vector g f p i (s,z)) y := by
  let G := fun y => metric g f (s,y)
  let a := fun y => p (s,y)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let U := fun z => metricDensity b (field G z) • scalarGradient (field G) a z
  have hg := metric_on h hs
  have hq : ContDiff ℝ ∞ a := hp.slice_smooth [] hs
  have hd (z) : metricDensity b (field G z) = rho g f (s,z) := by
    rw [metricDensity_of_positive _ (hg.symm z (mem_univ z))
      (fun v hv => Parabolic.Graph.form_positive (Parabolic.Graph.gamma_positive (h.definite _) _) hv)]
    exact congrArg (fun A : Mat 2 => √A.det) (RicciCoordinates.gram_form (G z))
  have he : DifferentiableAt ℝ U y :=
    (((hg.density_smooth b).contDiffAt (isOpen_univ.mem_nhds (mem_univ y))).differentiableAt
      (by simp)).smul (((hg.smooth_scalarGradient hq.contDiffOn).contDiffAt
        (isOpen_univ.mem_nhds (mem_univ y))).differentiableAt (by simp))
  have hv (i : Fin 2) : (fun z => vector g f p i (s,z)) = (EuclideanSpace.proj i) ∘ U := by
    funext z
    change _ = (metricDensity b (field G z) • scalarGradient (field G) a z) i
    rw [PiLp.smul_apply,smul_eq_mul,hd,component hg]
    rfl
  change rho g f (s,y) * scalarLaplace (field G) a y = _
  rw [← hd,weighted_trace hg hq,Chart.traceL_eq_sum _ (RicciCoordinates.basis 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,partialY,hv,((EuclideanSpace.proj i).hasFDerivAt.comp y he.hasFDerivAt).fderiv]
  rfl

end Curvature.Initial.StripParabolic
