import Curvature.Optical.AngularGeometry.CurvatureFields

/-!
# Agreement with the null decomposition

For `st:fm114-1:geometry`. In every positive orthonormal frame `T,e₁,e₂,N` the fields `α`, `β`, `ρ`
and `σ` are the components `α`, `β`, `ρ` and `ς` of `st:mainresultpres:retained-null:algebra` with
`V = N`, for the oriented Weyl form given by the curvature of the slab.
-/

open Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.PositivePhase

open Bel.Null (Index axis)
open NormalSlab

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A} {b : Basis Slot ℝ (ℝ × E)} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)

include hp hθ

section Forms

variable {o : Orientation ℝ (ℝ × E) Slot} (h : P.Frame o p θ b)
include h

theorem Frame.lorentz : Observer.LorentzFrame (D.flat p).toLinearMap b 0 := (h.at hp hθ).frame

theorem Frame.oriented : b.orientation = o := (h.at hp hθ).orientation

theorem Frame.alpha (a c : Index) :
    P.alpha p θ (axis b a) (axis b c) = Bel.Null.alpha b (D.curv p) a c := by
  rw [alpha_at hp hθ,curv_at (P := P) hp hθ]
  exact (h.at hp hθ).alpha a c

theorem Frame.beta (a : Index) : P.beta p θ (axis b a) = Bel.Null.beta b (D.curv p) a := by
  rw [beta_at hp hθ,curv_at (P := P) hp hθ]
  exact (h.at hp hθ).beta a

theorem Frame.rho : P.rho p θ = Bel.Null.rho b (D.curv p) := by
  rw [rho_at hp hθ,curv_at (P := P) hp hθ]
  exact (h.at hp hθ).rho

/-- In a vacuum the curvature is an oriented Weyl form. -/
theorem Frame.weyl (hv : D.Vacuum) : Bel.IsWeyl (D.flat p) (D.curv p) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [curv_at (P := P) hp hθ]
  exact LocalMetric.weyl (chart_ricci hv (preferred_atlas p) (P.open_angles _))
    (mem_point hp hθ).1 (h.at hp hθ).flat (h.at hp hθ).frame

end Forms

theorem Frame.sigma (o : D.Oriented) (h : P.Frame (o.fibre p) p θ b) :
    P.sigma o p θ = Bel.Null.sigma b (D.curv p) (D.flat p) (o.fibre p) := by
  rw [sigma_at hp hθ,curv_at (P := P) hp hθ]
  exact (h.at hp hθ).sigma

end Curvature.Optical.AngularGeometry.PositivePhase
