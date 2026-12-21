import Curvature.Parabolic.Graph.Identities.Shape.Compatibility
import Curvature.Parabolic.Graph.Identities.Shape.Normal

/-!
# Second fundamental form of a graph

Lemma 20.16(a), `st:parabolic:graph-identities`. Differentiate
orthogonality using metric compatibility on a fixed spatial slice.
The normal component of the derivative of the tangent vector has
the opposite sign to the chosen second fundamental form.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph.SpatialRegular
open RicciCoordinates (form grad)
open Sobolev (axis)

variable {J : Set ℝ} {f : Label → ℝ} {g k : Field} {R : ℝ} {w : Label}
    (h : SpatialRegular J f)
include h

theorem normal_nabla (hp : ∀ x, (g x).PosDef) (hw : w ∈ strip J) (i j : Fin 2) :
    form (g (Φ f w)) (normal g f w) (nabla g f i (tangent f j) w) =
      (weight g f w)⁻¹ * (hessian f w i j + C (g (Φ f w)) (grad g (Φ f w)) (slope f w) i j) := by
  rw [nabla,h.spatial_tangent hw,normal,form_N (hp _),inner_add_right]
  have he : ⟪q (slope f w),point 0 (hessian f w i j)⟫ = hessian f w i j := by
    rw [q,point_inner,inner_zero_right,zero_add,one_mul]
  rw [he]
  rfl

theorem theta_of_metric (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef)
    (hw : w ∈ strip J) (i j : Fin 2) :
    theta g f w i j = -(weight g f w)⁻¹ *
      (hessian f w i j + C (g (Φ f w)) (grad g (Φ f w)) (slope f w) i j) := by
  have hd := h.metric_line hg hp hw.1 w.2 i (V := normal g f) (Y := tangent f j)
    (h.contDiff_normal hg hp hw.1) (h.contDiff_tangent hw.1 j)
  have he : (fun y => form (g (Φ f (w.1,y))) (normal g f (w.1,y)) (tangent f j (w.1,y))) =
      fun _ => 0 := funext fun _ => form_N_X (hp _) _ _
  rw [he] at hd
  have hz : theta g f w i j +
      form (g (Φ f w)) (normal g f w) (nabla g f i (tangent f j) w) = 0 :=
    hd.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  rw [h.normal_nabla hp hw] at hz
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left hz

theorem theta_eq (hD : Data R g k) (hw : w ∈ strip J) (i j : Fin 2) :
    theta g f w i j = -(weight g f w)⁻¹ *
      (hessian f w i j + C (g (Φ f w)) (grad g (Φ f w)) (slope f w) i j) :=
  h.theta_of_metric hD.metric hD.positive hw i j

theorem mean_eq (hD : Data R g k) (hw : w ∈ strip J) :
    mean g f w = -(weight g f w)⁻¹ *
      (trace (metric g f w) (hessian f w) +
       trace (metric g f w) (C (g (Φ f w)) (grad g (Φ f w)) (slope f w))) := by
  simp only [mean,trace,h.theta_eq hD hw,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Curvature.Parabolic.Graph.SpatialRegular
