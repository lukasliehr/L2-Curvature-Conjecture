import Curvature.Exterior.GraphLapse.Equation.Operator
import Curvature.Geometry.ConnectionScaling

/-!
# Scalar Laplacian under a scaled isometry

For `st:fd094-1:graph-lapse`, use the physical metric multiplied by
the inverse square of the coordinate scale. This preserves its
connection. Each of the two arguments of the pulled Hessian then
contributes one scale factor.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Interior (Space)
open Chart (Form MetricPullbackOn scalarLaplace scalarHessian gram)
open RicciCoordinates (basis)

variable {V : Set Space} {z : Space} {F : Space → Space} {g h : Space → Form Space}
    {n : Space → ℝ}

private theorem hessian_transfer (P : MetricPullbackOn F h g V V univ)
    (hn : ContDiff ℝ ∞ n) (hz : z ∈ V) (v w : Space) :
    scalarHessian h (n ∘ F) z v w =
      scalarHessian g n (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) := by
  have hF := (P.contDiffAt hz).differentiableAt (by simp)
  have hd := (P.contDiffAt_fderiv hz).differentiableAt (by simp)
  have hc := (hn.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (F z)
  have he : fderiv ℝ (n ∘ F) =ᶠ[𝓝 z] fun y =>
      (fderiv ℝ n (F y)).comp (fderiv ℝ F y) := by
    filter_upwards [P.source.isOpen.mem_nhds hz] with y hy
    exact fderiv_comp y (hn.differentiable (by simp) _)
      ((P.contDiffAt hy).differentiableAt (by simp))
  have hs : fderiv ℝ (fderiv ℝ (n ∘ F)) z v w =
      fderiv ℝ n (F z) (fderiv ℝ (fderiv ℝ F) z v w) +
        fderiv ℝ (fderiv ℝ n) (F z) (fderiv ℝ F z v) (fderiv ℝ F z w) := by
    have h₁ : DifferentiableAt ℝ (fun y => fderiv ℝ n (F y)) z := hc.comp z hF
    rw [he.fderiv_eq,fderiv_clm_comp h₁ hd,fderiv_fun_comp z hc hF]
    rfl
  rw [scalarHessian,scalarHessian,Chart.oneFormD_apply,Chart.oneFormD_apply,hs,
    he.eq_of_nhds,ContinuousLinearMap.comp_apply,P.christoffel_map hz,map_add]
  abel

theorem scaled_laplace {a : ℝ} (ha : 0 < a) (hg : Chart.IsMetricOn g univ)
    (P : MetricPullbackOn F h ((a^2)⁻¹ • g) V V univ) (hn : ContDiff ℝ ∞ n)
    (hz : z ∈ V) (b : Basis (Fin 3) ℝ Space)
    (hD : ∀ i, fderiv ℝ F z (basis 3 i) = a • b i)
    (hb : gram (h z) (basis 3) = gram (g (F z)) b) :
    scalarLaplace h (n ∘ F) z = a^2 * scalarLaplace g n (F z) := by
  have he : scalarHessian ((a^2)⁻¹ • g) n (F z) = scalarHessian g n (F z) := by
    unfold scalarHessian Chart.oneFormD
    rw [hg.christoffel_scale (by positivity : 0 < (a^2)⁻¹) (mem_univ (F z))]
  rw [scalarLaplace,scalarLaplace,P.source.metricTrace_eq_sum hz (basis 3),
    hg.metricTrace_eq_sum (mem_univ _) b,hb,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hessian_transfer P hn hz,he,hD,hD]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

end Curvature.Exterior.GraphLapse
