import Curvature.Exterior.Column.Ambient.Metric
import Curvature.Geometry.Temporal.Fields
import Curvature.Geometry.EmbeddedClock
import Curvature.Graph.WeakCoordinates.Basic

/-!
# Geometric derivatives in the ambient column chart

For step 2 of `st:fd094-1:comparison`, the open representative
on the entire Cartesian model computes covariant derivatives in
every direction. The Ricci identity is asserted only on the physical
interval, including the two faces.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column.Identities

open Einstein (X SpatialVector Sym point)
open Einstein.BottomConstraints (NormalExtension ambient domain Data)
open Temporal.Interior (chartD_apply representative)

local notation "D₄" => 𝓘(ℝ,X)
local notation "S₃" => 𝓘(ℝ,SpatialVector)
local notation "T" => Einstein.BottomConstraints.normal

variable {S : ℝ} {n : X → ℝ} {g : X → Sym 3} (A : NormalExtension S univ n g)
    (ha : A.V = univ) (m : SmoothMetric D₄ (ambientMetric A))
    {N : ∀ z : X, TangentSpace D₄ z} (he : ∀ z, N z = T A.N z)

include ha

theorem ricci (d : Data S univ n g) {z : X} (hz : z ∈ domain S univ) :
    m.ricciJet 0 z = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  change Chart.ricci (m.representative z) (extChartAt D₄ z z)
    (chartD D₄ z z (v 0)) (chartD D₄ z z (v 1)) = 0
  have hh := Temporal.Interior.ricci_eq (full_metric A ha) z (v 0) (v 1)
  rw [A.ricci d ⟨hz,ha.ge (mem_univ _)⟩] at hh
  exact hh

include he

theorem normal_rep (a z : X) : VectorRepresentative D₄ N a z (T A.N) univ := by
  have hs : ContDiffOn ℝ ∞ (T A.N) A.V :=
    (A.lapse.inv fun y hy => (A.positive y hy).ne').smul contDiffOn_const
  rw [ha] at hs
  refine ⟨isOpen_univ,mem_univ _,hs,?_⟩
  intro y hy
  obtain ⟨p,hp,rfl⟩ := (extChartAt D₄ a).surjOn hy.1
  rw [vectorEntry_apply hp,chartD_apply]
  exact (he p).symm

theorem normal_field : SmoothField D₄ N :=
  fun p a _ => ⟨_,_,normal_rep A ha he a p⟩

theorem derivative (z v : X) :
    m.vectorDerivative N z v =
      fderiv ℝ (T A.N) z v + Chart.christoffel (ambient A.N A.G) z v (T A.N z) := by
  have hd := m.vectorDerivative_eval (chartExtensions_of_smooth contMDiff_id)
    (normal_field A ha he) (representative (full_metric A ha) z) (normal_rep A ha he z z) v
  rw [chartD_apply,chartD_apply] at hd
  exact hd

end Curvature.Exterior.Column.Identities
