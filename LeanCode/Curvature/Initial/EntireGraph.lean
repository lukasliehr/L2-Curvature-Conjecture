import Curvature.Initial.EntireGraph.Area
import Curvature.Initial.Local.Rotations

/-!
# Area and scalar derivatives of an entire graph

Lemma 49.38 (`st:fd062-3:graph`). Every unit normal admits an
orthonormal chart of its orthogonal complement. In such a chart
`F Q f` adds the height times the normal, and `foot Q` gives the
smooth inverse on its image. The area formula is `chart_area`.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal ContDiff Matrix.Norms.Frobenius Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.EntireGraph
open Parabolic.Graph (Plane Ambient Field)
open RicciCoordinates (Mat form)
open Sobolev (axis)

theorem coordinates (ν : Angular.Sphere) :
    ∃ Q : Mat 3, Qᵀ * Q = 1 ∧ euclideanOperator Q (axis 2) = ν.val ∧
      Isometry (base Q) ∧ range (base Q) = {x | ⟪x,ν.val⟫ = 0} ∧
      ∀ (f : Plane → ℝ) y, F Q f y = base Q y + f y • ν.val := by
  obtain ⟨Q,hQ,hν⟩ := Local.Rotation.exists_matrix ν
  exact ⟨Q,hQ,hν,base_isometry hQ,by rw [base_range hQ,hν],fun f y => by rw [graph_eq,hν]⟩

theorem entire_graph {Q : Mat 3} {g : Field} {f : Plane → ℝ} {L : ℝ}
    (hQ : Qᵀ * Q = 1) (hg : ∀ x, (g x).PosDef) (hb : ∀ x, Comparable (g x))
    (hf : ContDiff ℝ ∞ f) (hl : ∀ y, ‖fderiv ℝ f y‖ ≤ L) :
    IsClosed (P Q f) ∧ Topology.IsClosedEmbedding (F Q f) ∧
    (∀ y v, 1/2 * ‖v‖^2 ≤ form (induced Q g f y) v v ∧
      form (induced Q g f y) v v ≤ M L * ‖v‖^2) ∧
    (∀ y, 1/2 ≤ rho Q g f y ∧ rho Q g f y ≤ areaBound L ∧ areaBound L ≤ M L) ∧
    (∀ x r, 0 < r →
      area Q g f (P Q f ∩ ball x r) ≤ ENNReal.ofReal (areaBound L * π * r^2) ∧
      area Q g f (P Q f ∩ closedBall x r) ≤ ENNReal.ofReal (areaBound L * π * r^2) ∧
      ENNReal.ofReal (areaBound L * π * r^2) ≤ ENNReal.ofReal (4 * M L * r^2)) ∧
    ∀ h : Ambient → ℝ, ContDiff ℝ ∞ h → ∀ y,
      dual (induced Q g f y) (fderiv ℝ (h ∘ F Q f) y) ≤ √2 * ‖fderiv ℝ h (F Q f y)‖ :=
  ⟨closed hQ hf,embedding hQ hf,induced_bounds hQ hb hl,rho_bounds hQ hg hb hl,
    fun x _ => balls hQ hg hb hf hl x,fun _ hh => scalar hb hf hh⟩

end Curvature.Initial.EntireGraph
