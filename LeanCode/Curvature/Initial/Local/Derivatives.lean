import Curvature.Initial.Local.Spatial

/-!
# Derivatives of the normal and the graph weight

The formulas of Definition 44.1 (`st:initial-local:notation`) use
ordinary spatial derivatives even at an included time endpoint.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Parabolic.Graph

open Sobolev (axis)

private theorem spatial_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : Label → V} {t : ℝ} (h : ContDiff ℝ 1 (fun y => u (t,y))) (y : Plane) (i : Fin 2) :
    HasDerivAt (fun s : ℝ => u (t,y + s • axis i)) (spatial i u (t,y)) 0 := by
  have hd := (h.differentiable one_ne_zero y).hasFDerivAt.hasLineDerivAt (axis i)
  rw [spatial,hd.lineDeriv]
  exact hd

namespace SpatialRegular

variable {J : Set ℝ} {f : Label → ℝ} {t : ℝ} {g : Field}
    (h : SpatialRegular J f) (hg : ContDiff ℝ ∞ g) (hp : ∀ x, (g x).PosDef) (ht : t ∈ J)

include h hg hp ht

theorem weight_derivative (y : Plane) (i : Fin 2) :
    spatial i (weight g f) (t,y) =
      spatial i (squareWeight g f) (t,y) / (2 * weight g f (t,y)) := by
  have hd := spatial_derivative (u := squareWeight g f) (h.contDiff_squareWeight hg hp ht) y i
  have hn : squareWeight g f (t,y + (0:ℝ) • axis i) ≠ 0 := by
    rw [zero_smul,add_zero]
    exact (form_positive (hp _).inv (q_ne _)).ne'
  have he := (hd.sqrt hn).deriv
  rw [zero_smul,add_zero] at he
  exact he

theorem normal_derivative (y : Plane) (i : Fin 2) :
    spatial i (normal g f) (t,y) =
      (weight g f (t,y))⁻¹ • spatial i (raised g f) (t,y) -
      (spatial i (weight g f) (t,y) / weight g f (t,y)^2) • raised g f (t,y) := by
  have hd := spatial_derivative (u := weight g f) (h.contDiff_weight hg hp ht) y i
  have hr := spatial_derivative (u := raised g f) (h.contDiff_raised hg hp ht) y i
  have hn : weight g f (t,y + (0:ℝ) • axis i) ≠ 0 := by
    rw [zero_smul,add_zero]
    exact (W_pos (hp _) _).ne'
  have he := ((hd.inv hn).smul hr).deriv
  simp only [Pi.inv_apply,zero_smul,add_zero,neg_div,neg_smul,← sub_eq_add_neg] at he
  exact he

end SpatialRegular
end Curvature.Parabolic.Graph
