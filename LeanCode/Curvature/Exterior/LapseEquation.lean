import Curvature.Exterior.LapseEquation.Coordinate
import Curvature.Green.Laplacian.Gradient

/-!
# The Poisson source of the lapse deficit

For `st:fd094-1:lapse-size` identify the Cartesian equation with
the divergence of the geometric gradient on each slice. The normal
product calculation takes place in local smooth extensions at the
two time faces and uses maximality only within the slab.
-/

open Set Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior

open Harmonic (X)
open Initial.Continuity (tensorLength)

theorem GreenLapse.Metric.laplace_coordinate {Λ : ℝ} {g : Parabolic.Graph.Field}
    (h : GreenLapse.Metric Λ g) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) (x : X) :
    Harmonic.laplacian h.riemannian u x = Chart.scalarLaplace (RicciCoordinates.field g) u x := by
  have hs : ContMDiffOn 𝓘(ℝ,X) 𝓘(ℝ,ℝ) 2 u univ :=
    (hu.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiff.contMDiffOn
  rw [Green.laplace_chart₂ h.riemannian GreenLapse.chart (mem_univ x)
    isOpen_univ hs (mem_univ x),Initial.Local.ambient,Temporal.Interior.coefficients_refl]
  rfl

private theorem complement (g : X → Chart.Form X) (u : X → ℝ) (x : X) :
    -Chart.scalarLaplace g (fun y => 1 - u y) x = Chart.scalarLaplace g u x := by
  have hd : fderiv ℝ (fun y => 1 - u y) = -fderiv ℝ u :=
    funext fun _ => fderiv_const_sub _
  have he : Chart.scalarHessian g (fun y => 1 - u y) x = -Chart.scalarHessian g u x := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [Chart.scalarHessian,Chart.oneFormD_apply,hd,fderiv_neg,neg_apply,Pi.neg_apply]
    abel
  rw [Chart.scalarLaplace,Chart.metricTrace,he,ContinuousLinearMap.comp_neg,map_neg,neg_neg]
  rfl

theorem Input.lapse_equation {p : Parameters} {η : ℝ} {f : Fields} (d : Input p η f)
    {t : ℝ} (ht : t ∈ Icc 0 f.S) (h : GreenLapse.Metric p.Λ (f.spatial t)) (x : X) :
    -Harmonic.laplacian h.riemannian (fun y => 1 - f.lapse t y) x =
      f.lapse t x * tensorLength (f.spatial t) (f.k t) x ^ 2 := by
  have hs : ContDiff ℝ ∞ (fun y => 1 - f.lapse t y) := contDiff_const.sub (d.leaf_lapse ht)
  rw [h.laplace_coordinate hs,complement,LapseEquation.coordinate d ht]

end Curvature.Exterior
