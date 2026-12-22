import Curvature.Exterior.GraphLapse.Coefficients.Basic
import Curvature.Exterior.Interior.Basic
import Curvature.Geometry.Bochner.Derivative

/-!
# Cartesian expression for the scalar Laplacian

For `st:fd094-1:graph-lapse`, taking the metric trace of the
covariant Hessian yields a second-order part and a negative trace
of the Christoffel symbols multiplying the gradient. Subtraction of
the constant one leaves both derivatives unchanged.
-/

open Metric Set
open scoped ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GraphLapse

open Extension.Ball.Density (D₁ D₂)
open Interior (Space)
open Parabolic.Graph (Field)
open RicciCoordinates (Γ field basis axis)

variable {h : Field} {V : Set Space} {z : Space}

theorem metric_two (ho : IsOpen V) (hs : ContDiffOn ℝ ∞ h V)
    (hp : ∀ x ∈ V, (h x).PosDef) : RicciCoordinates.Metric₂ h V :=
  ⟨ho,hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2),
    fun _ hx => Matrix.isHermitian_iff_isSymm.mp (hp _ hx).isHermitian,
    fun _ hx => (hp _ hx).det_pos.ne'⟩

private theorem drift (h : Field) (z v : Space) :
    ⟪B h z,v⟫ = -(∑ i, ∑ j, A h z i j * ∑ k, Γ h k i j z * v k) := by
  rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct]
  simp only [B_apply,neg_mul,Finset.sum_neg_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  apply congrArg Neg.neg
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem operator_eq (ho : IsOpen V) (hs : ContDiffOn ℝ ∞ h V)
    (hp : ∀ x ∈ V, (h x).PosDef) (hz : z ∈ V) (u : Space → ℝ) :
    Interior.J (A h) (B h) (fun w => u w - 1) z = Chart.scalarLaplace (field h) u z := by
  have hm := metric_two ho hs hp
  have hc := RicciCoordinates.chart_metric hm hs
  have hΓ (i j : Fin 3) :
      fderiv ℝ u z (Chart.christoffel (field h) z (axis i) (axis j)) =
        ∑ k, Γ h k i j z * D₁ u z k := by
    rw [← Sobolev.sum_coord_axis (Chart.christoffel (field h) z (axis i) (axis j)),map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul,RicciCoordinates.Γ_chart hm hs hz]
    rfl
  have he : fderiv ℝ (fun w => u w - 1) = fderiv ℝ u := funext fun _ => fderiv_sub_const _
  have h₁ : D₁ (fun w => u w - 1) = D₁ u := by unfold D₁; rw [he]
  have h₂ : D₂ (fun w => u w - 1) = D₂ u := by unfold D₂; rw [he]
  rw [Interior.J,h₁,h₂,drift,Chart.scalarLaplace,hc.metricTrace_eq_sum hz (basis 3)]
  rw [← sub_eq_add_neg]
  simp only [field,RicciCoordinates.gram_form,RicciCoordinates.basis_apply,
    Chart.scalarHessian,Chart.oneFormD_apply,hΓ,mul_sub,Finset.sum_sub_distrib]
  rfl

end Curvature.Exterior.GraphLapse
