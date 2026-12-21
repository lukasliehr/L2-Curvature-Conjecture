import Curvature.Graph.Coefficients.State
import Curvature.Graph.SpatialFlow

/-!
# Normalized second spatial derivative along the flow

Solve the derivative bounds in order. The first spatial derivative
has a bounded smooth coefficient times one metric derivative.
For the normalized second derivative the differentiated flow
equation has only a second derivative or two first derivatives.
This gives the smaller majorant at every order, including zero.
-/

open Filter Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Coefficients
open scoped Curvature.Graph.SpatialFlow Curvature.Graph.SmoothMap
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
open Einstein (Sym)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open FirstJets (Jet)
local notation "I" => 𝓘(ℝ,X)

universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {m : ℕ}

namespace Sample
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

theorem curvature_zero : JetBound 0 (base : Sample.{u,v} Z B m → Point) H (fun i => i.curvature ∘ timeMap) := by
  refine JetBound.of_zero (fun i => ?_) H_nonneg
    (mul_nonneg (SpatialFlow.cost_nonneg Z) (Strip.positive Z).le) ?_
  · exact ((SpatialFlow.R_smooth_time i.out i.label i.chart i.x).contDiffAt
      (isOpen_Ioo.mem_nhds (Strip.time_flow Z i.time))).comp _ timeMap.contDiff.contDiffAt
  · intro i
    exact (SpatialFlow.R_bound i.out i.label i.chart i.time i.x).trans
      (mul_le_mul_of_nonneg_left (Envelopes.two_le_H i.out i.label i.chart m i.x)
        (mul_nonneg (SpatialFlow.cost_nonneg Z) (Strip.positive Z).le))

theorem curvature_jets : JetBound m (base : Sample.{u,v} Z B m → Point) H (fun i => i.curvature ∘ timeMap) := by
  by_cases hm : m = 0
  · subst m
    exact curvature_zero
  have hd := (state_jets.{u,v} (Z := Z) (B := B) (m := m)).lower (by omega : m-1 ≤ m+1)
  have hl := JetBound.act (F := SpatialFlow.DDG) (G := SpatialFlow.Hessian)
    ((compact_state SpatialFlow.Rlinear_smooth (m-1)).comp hd) (second_on_path.{u,v} (Z := Z) (B := B) (m := m))
  have hf := (first_jets.{u,v} (Z := Z) (B := B) (m := m)).lower (by omega : m-1 ≤ m)
  have hq₀ := JetBound.act (F := SpatialFlow.DG) (G := SpatialFlow.DG →L[ℝ] SpatialFlow.Hessian)
    ((compact_state SpatialFlow.Rquadratic_smooth (m-1)).comp hd) hf
  have hq := (JetBound.apply (F := SpatialFlow.DG) (G := SpatialFlow.Hessian) hq₀ hf).change_weight H_nonneg
      (show 0 ≤ 2 * (1 + |Envelopes.pointCost Z B m|) by positivity) D_sq
  refine (JetBound.time_succ timeMap curvature_zero (hl.add hq) ?_).lower (by omega)
  intro i
  filter_upwards [continuous_fst.continuousAt.eventually
    (isOpen_Ioo.eventually_mem (Strip.time_flow Z i.time))] with z hz
  have hh := ((SpatialFlow.R_smooth_time i.out i.label i.chart i.x).contDiffAt
    (isOpen_Ioo.mem_nhds hz)).differentiableAt (by simp)
  have he : deriv i.curvature z.1 = _ := SpatialFlow.R_time_coeff i.out i.label i.chart hz i.x
  exact he ▸ hh.hasDerivAt

end Sample
end Curvature.Graph.Coefficients
