import Curvature.Heat.Plane.Metric
import Curvature.Heat.Plane.Coframe
import Curvature.Geometry.InverseMetric
import Curvature.Measure.Divergence.Weight

/-!
# The divergence of the weighted inverse metric

Lemma 22.11(1) (`st:heat-a:form-domain`). Differentiate the inverse
pairing on coordinate covectors. One Christoffel contribution cancels
the derivative of the volume density, leaving exactly the connection
term of the old covector slot.
-/

open Filter Set Module
open scoped Matrix ContDiff Topology
noncomputable section

namespace Curvature.Heat.Plane.Comparable

open Sobolev (axis sum_coord_axis)

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "b" => OrthonormalBasis.toBasis e

private def dual (i : Fin 2) : X →L[ℝ] ℝ := ((b).coord i).toContinuousLinearMap

private theorem dual_apply (i : Fin 2) (v : X) : dual i v = v i := by
  change (b).repr v i = _
  rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]

variable {c : ℝ} (P : Comparable c)

theorem gram_eq (x : X) : Chart.gram (P.g x) b = P.matrix x := by
  ext i j
  simp only [Chart.gram_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
    matrix,Matrix.of_apply,axis]

theorem inv_symm (x : X) (i j : Fin 2) : (P.matrix x)⁻¹ i j = (P.matrix x)⁻¹ j i := by
  rw [← P.gram_eq]
  exact P.chart.inverse_gram_symm (mem_univ x) b i j

private theorem inv_eq (i j : Fin 2) :
    (fun x => (P.matrix x)⁻¹ i j) = fun x => Chart.cometric P.g x (dual i) (dual j) := by
  funext x
  rw [← P.gram_eq]
  exact (P.chart.cometric_eq_inv_gram (mem_univ _) b i j).symm

private theorem inverse_component (x : X) (i j : Fin 2) :
    (P.g x).inverse (dual j) i = (P.matrix x)⁻¹ i j :=
  (dual_apply _ _).symm.trans (congrFun (P.inv_eq i j).symm x)

private theorem gamma_raised (x : X) (i j k : Fin 2) :
    dual j (Chart.christoffel P.g x (axis i) ((P.g x).inverse (dual k))) =
      ∑ l, (P.matrix x)⁻¹ l k * P.Γ j i l x := by
  conv_lhs => rw [← sum_coord_axis ((P.g x).inverse (dual k))]
  simp only [map_sum,map_smul,smul_eq_mul,dual_apply,P.inverse_component,Γ]

theorem inverse_partial (x : X) (i j k : Fin 2) :
    fderiv ℝ (fun y => (P.matrix y)⁻¹ j k) x (axis i) =
      -((∑ l, (P.matrix x)⁻¹ l j * P.Γ k i l x) +
        ∑ l, (P.matrix x)⁻¹ l k * P.Γ j i l x) := by
  rw [P.inv_eq,P.chart.cometric_deriv (mem_univ x),P.chart.compatible (mem_univ x),
    P.symm x (Chart.christoffel _ _ _ _),
    (P.chart.invertible x (mem_univ x)).self_apply_inverse,
    (P.chart.invertible x (mem_univ x)).self_apply_inverse,P.gamma_raised,P.gamma_raised]

theorem density_partial (x : X) (i : Fin 2) :
    fderiv ℝ P.ρ x (axis i) = (∑ l, P.Γ l i l x) * P.ρ x := by
  have he : metricDensity e ∘ P.g = P.ρ := by
    funext y
    rw [Function.comp_apply,metricDensity,P.gram_eq,abs_of_pos (P.det_pos y)]
    rfl
  have h := (P.chart.christoffel_trace (mem_univ x) e (axis i)).2
  rw [he,← Function.comp_apply (f := metricDensity e),he,Chart.traceL_eq_sum _ b] at h
  simp only [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply] at h
  exact (div_eq_iff (P.density_pos x).ne').mp h.symm

/-- Coefficient of the coordinate divergence in the integration by
parts formula, with the density included. -/
def flux (i j : Fin 2) (x : X) := P.ρ x * (P.matrix x)⁻¹ i j

theorem flux_smooth (i j : Fin 2) : ContDiff ℝ ∞ (P.flux i j) :=
  P.density_smooth.mul (P.inverse_smooth i j)

theorem flux_partial (x : X) (i j : Fin 2) :
    fderiv ℝ (P.flux i j) x (axis i) =
      -((∑ k, P.flux i k x * P.Γ j i k x) + ∑ k, P.flux k j x * P.Γ i i k x) +
        ∑ k, P.flux i j x * P.Γ k k i x := by
  unfold flux
  rw [fderiv_fun_mul (P.density_smooth.differentiable (by simp) x)
    ((P.inverse_smooth i j).differentiable (by simp) x),add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,P.inverse_partial,P.density_partial]
  simp only [P.inv_symm x _ i,P.Γ_symm _ i,Fin.sum_univ_two]
  ring

theorem divergence_flux (j : Fin 2) (x : X) :
    (∑ i, fderiv ℝ (P.flux i j) x (axis i)) =
      -∑ i, ∑ k, P.flux i k x * P.Γ j i k x := by
  simp only [P.flux_partial,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i k => P.flux k j x * P.Γ i i k x)]
  ring

end Curvature.Heat.Plane.Comparable
