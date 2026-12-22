import Curvature.Exterior.GraphBounds
import Curvature.Exterior.Interior.Basic

/-!
# Graph equation and spatial coefficients

For `st:fd094-1:graph-jets`, hold the source time fixed. The
Christoffel symbol uses all spacetime variables of the target metric.
Its tangential slots and the annihilating covector use the very same
slope as the induced metric.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (X Mat SpatialVector metric spacePart)
open GraphBounds (tangent induced)
open Extension.Ball.Density (D₁)
open Sobolev (classicalGradient axis)

variable {p : Parameters} {η τ M H : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C)
    (Y : ℝ × SpatialVector → SpatialVector) (t : ℝ) (z : SpatialVector)

def u : ℝ := d.height Y t z - t

def slope : SpatialVector := D₁ (u d Y t) z

def A : Mat 3 := (d.graphMetric Y t z)⁻¹

def θ (p : SpatialVector) (v : X) := v 0 - ⟪p,spacePart v⟫

def forcing : ℝ :=
  -(∑ i, ∑ k, A d Y t z i k * θ (slope d Y t z)
    (Chart.christoffel (metric d.G) (d.graph Y t z)
      (tangent (slope d Y t z) i) (tangent (slope d Y t z) k)))

theorem derivative_u : fderiv ℝ (u d Y t) z = fderiv ℝ (d.height Y t) z :=
  fderiv_sub_const t

theorem slope_eq : slope d Y t z = classicalGradient (d.height Y t) z := by
  rw [slope,D₁,derivative_u]
  rfl

theorem tangent_eq (i : Fin 3) : tangent (slope d Y t z) i = d.graphTangent Y t z (axis i) := by
  rw [d.graphTangent_axis,slope_eq]
  rfl

theorem A_eq : A d Y t z = (induced (d.G (d.graph Y t z)).val (slope d Y t z))⁻¹ := by
  rw [A,d.graphMetric_induced,slope_eq]

end Curvature.Exterior.GraphJets
