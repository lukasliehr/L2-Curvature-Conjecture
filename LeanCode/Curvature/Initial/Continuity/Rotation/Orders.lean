import Curvature.Initial.Continuity.Rotation.Prepared
import Curvature.Initial.Continuity.Rotation.Connection
import Curvature.Initial.Continuity.Data

/-!
# Ordered Cartesian norms under orthogonal changes of axes

Definition 45.1(A2) (`st:initial-cont:setting`). Both derivative
slots in the Hessian are ordered, so Parseval can be applied
successively, holding every other index fixed.
-/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Continuity.Rotation

open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat grad hess coord)
open Sobolev (axis)
open Local (rotate iso iso_apply conjugate)

variable {Q : Mat 3} (hQ : Qᵀ * Q = 1) {g : Field}

theorem derivative (Q : Mat 3) (hg : ContDiff ℝ ∞ g) (x v : Ambient) :
    fderiv ℝ (rotate Q g) x v =
      conjugate Q (fderiv ℝ g (euclideanOperator Q x) (euclideanOperator Q v)) :=
  DFunLike.congr_fun ((conjugate Q).hasFDerivAt.comp x
    (((hg.differentiable (by simp) _).hasFDerivAt).comp x
      (euclideanOperator Q).hasFDerivAt)).fderiv v

theorem hessian (Q : Mat 3) (hg : ContDiff ℝ ∞ g) (x u v : Ambient) :
    fderiv ℝ (fun y => fderiv ℝ (rotate Q g) y v) x u =
      conjugate Q (fderiv ℝ (fderiv ℝ g) (euclideanOperator Q x)
        (euclideanOperator Q u) (euclideanOperator Q v)) := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiable (by simp)
  have he := Chart.hasFDerivAt_eval (hd (euclideanOperator Q x)).hasFDerivAt (euclideanOperator Q v)
  simp_rw [derivative Q hg]
  exact DFunLike.congr_fun ((conjugate Q).hasFDerivAt.comp x
    (he.comp x (euclideanOperator Q).hasFDerivAt)).fderiv u

theorem hessian_base (hg : ContDiff ℝ ∞ g) (x u v : Ambient) :
    fderiv ℝ (fun y => fderiv ℝ g y v) x u = fderiv ℝ (fderiv ℝ g) x u v := by
  have hd : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiable (by simp)
  exact DFunLike.congr_fun (Chart.hasFDerivAt_eval (hd x).hasFDerivAt v).fderiv u

include hQ

theorem matrix_sum (T : Ambient →L[ℝ] Mat 3) :
    (∑ i, ‖T (euclideanOperator Q (axis i))‖^2) = ∑ i, ‖T (axis i)‖^2 := by
  simp only [frobenius_norm_sq]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => sum_sq hQ ((coord a b).comp T)

theorem bilinear_sum (T : Ambient →L[ℝ] Ambient →L[ℝ] Mat 3) :
    (∑ i, ∑ j, ‖T (euclideanOperator Q (axis i)) (euclideanOperator Q (axis j))‖^2) =
      ∑ i, ∑ j, ‖T (axis i) (axis j)‖^2 := by
  simp_rw [matrix_sum hQ]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => matrix_sum hQ (T.flip (axis j))

theorem length (hg : ContDiff ℝ ∞ g) (x : Ambient) :
    orderedLength (rotate Q g) x = orderedLength g (euclideanOperator Q x) := by
  let y := euclideanOperator Q x
  have h₁ (i : Fin 3) : grad (rotate Q g) x i =
      conjugate Q (fderiv ℝ g y (euclideanOperator Q (axis i))) := derivative Q hg _ _
  have h₂ (i j : Fin 3) : hess (rotate Q g) x i j =
      conjugate Q (fderiv ℝ (fderiv ℝ g) y (euclideanOperator Q (axis i))
        (euclideanOperator Q (axis j))) := hessian Q hg _ _ _
  have h₃ (i j : Fin 3) : hess g (euclideanOperator Q x) i j =
      fderiv ℝ (fderiv ℝ g) y (axis i) (axis j) := hessian_base hg _ _ _
  simp only [orderedLength,conjugate_diff hQ,conjugate_norm hQ,h₁,h₂,h₃]
  rw [matrix_sum hQ,bilinear_sum hQ]
  rfl

theorem ordered (hg : ContDiff ℝ ∞ g) : orderedNorm (rotate Q g) = orderedNorm g := by
  have he : orderedLength (rotate Q g) = orderedLength g ∘ iso hQ := funext (length hQ hg)
  have hm : MeasurableEmbedding (iso hQ) := (iso hQ).toHomeomorph.measurableEmbedding
  rw [orderedNorm,orderedNorm,he,← hm.eLpNorm_map_measure,(iso hQ).measurePreserving.map_eq]

end Curvature.Initial.Continuity.Rotation
