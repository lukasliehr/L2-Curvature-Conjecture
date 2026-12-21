import Curvature.Graph.Ordered.Geometry.Height

/-!
# Point evaluation of the implicit branch

For `st:a15-graph:ordered`, evaluation on the chosen continuous
representative has the same uniform bound as the label estimates.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped Manifold ContDiff Topology
open scoped Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.Ordered
open Harmonic (X)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Weighted.Elliptic (JacobiData)
open SmoothMap (rep)
local notation "I" => 𝓘(ℝ,X)
local notation "R₁" => 𝓘(ℝ,ℝ)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (Z : Plan L Λ M) (D : JacobiData Y)
    {δ : ℝ} (hd : δ ∈ Ico (-1/2:ℝ) 0)
    {g k : BilinearField I Y} {hg : IsRiemannian I g}
    (d : D.Member hg k) (y : Y)

def evaluation : D.core.XSpace δ →L[ℝ] ℝ :=
  let L : D.core.XSpace δ →ₗ[ℝ] ℝ :=
    { toFun := fun u => rep D hd d u y
      map_add' := fun u v => congrFun (SmoothMap.rep_add D hd d u v) y
      map_smul' := fun a u => congrFun (SmoothMap.rep_smul D hd d a u) y }
  L.mkContinuous (heightCost Z D hd) fun u => by
    change ‖rep D hd d u y‖ ≤ _
    rw [Real.norm_eq_abs]
    exact value_bound Z D hd d u y

theorem evaluation_apply (u : D.core.XSpace δ) :
    evaluation Z D hd d y u = rep D hd d u y := rfl

theorem evaluation_bound : ‖evaluation Z D hd d y‖ ≤ heightCost Z D hd := by
  refine ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (heightCost_one Z D hd))
    fun u => ?_
  rw [evaluation_apply,Real.norm_eq_abs]
  exact value_bound Z D hd d u y

end Curvature.Graph.Ordered
