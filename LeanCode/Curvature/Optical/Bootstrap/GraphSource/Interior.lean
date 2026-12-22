import Curvature.Optical.Bootstrap.GraphSource.Bounds
import Curvature.Optical.Negative.Bianchi

/-!
# Comparing the incoming lists on the open slab

Use the same product chart as the closed geometry at the point
of evaluation. The chart transition transports all four slots of
curvature, including the two different repeated null vectors in
the outgoing and incoming components.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData NormalFoliation
open Sharp (X)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} (ht : z.1 ∈ Ioo 0 s)

local notation "S" => 𝓘(ℝ,E)
local notation "A₀" => 𝓘(ℝ,ℝ × E)
local notation "q" => G.point z ht
local notation "φ" => chartAt E (G.x z)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def tangentRead (v : TangentSpace A₀ q) :=
  linear (chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)) (mem_chart_source E (G.x z)) v

theorem tangentRead_four (u v w y : TangentSpace A₀ q) :
    G.d.ambient.smooth.four q u v w y = Bel.value (G.curvature z)
      (G.tangentRead ht u) (G.tangentRead ht v) (G.tangentRead ht w) (G.tangentRead ht y) := by
  rw [curvature,G.d.tensorIn_apply]
  exact (G.d.curvature_box (chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z))
    (mem_chart_source E (G.x z)) u v w y).symm

theorem tangentRead_L : G.tangentRead ht (G.d.interior.L q) = G.outgoing z := by
  have he := G.d.linear_L (chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z))
    (G.d.interior_mem (G.point_domain ht)) (mem_chart_source E (G.x z))
  rw [G.d.L_interior (G.point_domain ht)] at he
  exact he

theorem tangentRead_B : G.tangentRead ht (G.d.interior.B q) = G.incoming z := by
  have he := G.d.linear_B (chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z))
    (G.d.interior_mem (G.point_domain ht)) (mem_chart_source E (G.x z))
  rw [G.d.B_interior (G.point_domain ht)] at he
  exact he

theorem tangentRead_lift (v : X) :
    G.tangentRead ht (G.openLift z ht v).val = G.columns z v :=
  G.openLift_chart ht (chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z))
    (mem_chart_source E (G.x z)) v

theorem rho_interior : G.d.interior.rho q = G.ρ z := by
  rw [Negative.rho,G.tangentRead_four ht,G.tangentRead_L,G.tangentRead_B,ρ]
  ring

theorem beta_interior (v : X) :
    oneFormEquiv _ (G.d.interior.beta q) (G.openLift z ht v).val =
      oneFormEquiv X (G.β z) v := by
  rw [G.d.interior.beta_apply,G.tangentRead_four ht,G.tangentRead_L,
    G.tangentRead_B,G.tangentRead_lift,G.β_apply]
  ring

theorem betaBar_interior (v : X) :
    oneFormEquiv _ (G.d.interior.betaBar q) (G.openLift z ht v).val =
      1/2 * Bel.value (G.curvature z) (G.columns z v) (G.incoming z) (G.incoming z)
        (G.outgoing z) := by
  rw [G.d.interior.betaBar_apply,G.tangentRead_four ht,G.tangentRead_L,
    G.tangentRead_B,G.tangentRead_lift]
  ring

end Curvature.Optical.Hodge.Geometry
