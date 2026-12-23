import Curvature.Restart.Completed.Spaces.Density
import Curvature.Restart.Completed.Spaces.Geometric
import Curvature.Restart.Completed.Spaces.Path

/-!
# Coordinate and geometric realizations

`st:restart:completed-wave:spaces` for a jointly smooth family of leaf metrics on `[r,b]`, `r < b`,
with `Λ⁻¹e ≤ g(t) ≤ Λe` and `L = ‖D_xg‖_{L^∞(I;L³(dx))} < ∞`. All claims hold at every time of the
closed interval with the same `L`.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form)
open Sobolev

/-- `E₀`, `E_*` and their intersection are Banach spaces. -/
theorem spaces_complete (η : Ioc (0:ℝ) 1) :
    CompleteSpace Energy ∧ CompleteSpace (Graph η) ∧ CompleteSpace (Inter η) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

/-- Pairs of compactly supported smooth functions are dense in all three spaces. -/
theorem tests_dense (η : Ioc (0:ℝ) 1) :
    DenseRange energyTest ∧ DenseRange (graphTest η) ∧ DenseRange (interTest η) :=
  ⟨energy_dense,graph_dense η,inter_dense η⟩

namespace LeafMetrics

variable {g : ℝ → Domain 3 → Form (Domain 3)} {r b Λ : ℝ} (h : LeafMetrics g r b Λ)
    (hL : metricSlope g r b < ⊤)
include h hL

/-- On every leaf `E_*` is the set of pairs with `v,w ∈ L⁶(dμ_t)` and `dv,dw,∇²v ∈ L²(dμ_t)`. -/
theorem geometric_pairs {t : ℝ} (ht : t ∈ Icc r b) (η : Ioc (0:ℝ) 1) (v w : Domain 3 → ℂ) :
    (∃ u : Graph η, ((Graph.position u).value : Domain 3 → ℂ) =ᵐ[volume] v ∧
      ((Graph.velocity u).value : Domain 3 → ℂ) =ᵐ[volume] w) ↔ GeometricPair (g t) v w :=
  graph_iff_geometric (h.slice hL ht) η v w

/-- `D₂ + ηZ₀` and the coordinate norm of `E_*`, with factor `C_Λ(1+L)`. -/
theorem graph_norms {t : ℝ} (ht : t ∈ Icc r b) {η : Ioc (0:ℝ) 1} (u : Graph η) :
    sizeTwo (g t) u + ENNReal.ofReal η * sizeZ (g t) (Graph.position u) ≤
        ENNReal.ofReal (graphConstant Λ * (1 + (metricSlope g r b).toReal)) * ENNReal.ofReal ‖u‖ ∧
      ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (graphConstant Λ * (1 + (metricSlope g r b).toReal)) *
        (sizeTwo (g t) u + ENNReal.ofReal η * sizeZ (g t) (Graph.position u)) :=
  graph_equivalence (h.slice hL ht) u

/-- `D₁` and the coordinate norm of `E₀`, with factor `Λ^{5/4}`. -/
theorem energy_norms {t : ℝ} (ht : t ∈ Icc r b) (u : Energy) :
    sizeOne (g t) u ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ENNReal.ofReal ‖u‖ ∧
      ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * sizeOne (g t) u :=
  energy_equivalence (h.slice hL ht) u

/-- The array at every time is the distributional Hessian of the position on that leaf. -/
theorem hessian_represents {t : ℝ} (ht : t ∈ Icc r b) {η : Ioc (0:ℝ) 1} (u : Graph η) :
    SquareHessian (g t) (differential (Graph.position u)) (leafHessian (g t) u) :=
  leafHessian_square (h.slice hL ht) u

/-- For a continuous path in `E_*` the Hessian is strongly continuous in `L²(dx)` as an array in the
coordinate basis. -/
theorem hessian_continuous {η : Ioc (0:ℝ) 1} (u : C(Icc r b,Graph η)) :
    ∃ H : C(Icc r b,Hessians), ∀ t : Icc r b,
      (H t : Domain 3 → Gradient 3 (Gradient 3 ℂ)) =ᵐ[volume]
        fun x => arr₂ (leafHessian (g t) (u t) x) :=
  ⟨⟨_,path_continuous h hL (axis_bounded h) u⟩,
    fun t => (pathArray_bound h hL (axis_bounded h) t.2 (u t)).1.coeFn_toLp⟩

/-- The same continuity in any orthonormal frame which is smooth on the closed slab. -/
theorem hessian_continuous_frame {e : ℝ → Domain 3 → Fin 3 → Domain 3} (he : LeafFrame g e r b)
    {η : Ioc (0:ℝ) 1} (u : C(Icc r b,Graph η)) :
    ∃ H : C(Icc r b,Hessians), ∀ t : Icc r b,
      (H t : Domain 3 → Gradient 3 (Gradient 3 ℂ)) =ᵐ[volume]
        fun x => frameArr (e t x) (leafHessian (g t) (u t) x) :=
  ⟨⟨_,path_continuous h hL (he.bounded h) u⟩,
    fun t => (pathArray_bound h hL (he.bounded h) t.2 (u t)).1.coeFn_toLp⟩

end LeafMetrics

end Curvature.Restart.Completed
